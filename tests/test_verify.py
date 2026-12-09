import os, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def test_zero_float_verifier():
    res = subprocess.run([sys.executable, "verify_zero_float.py"], cwd=ROOT, capture_output=True, text=True, check=True)
    assert "[SUITE 1 PASS]" in res.stdout
    assert "[SUITE 2 PASS]" in res.stdout
    assert "[SUITE 3 PASS]" in res.stdout
    assert "[SUITE 4 PASS]" in res.stdout
    assert "[SUITE 5 PASS]" in res.stdout
    assert "f9be8b08bfa83b49e888800d5ee5b970614c8edd1efa7f4625c7d81b2714880f" in res.stdout
