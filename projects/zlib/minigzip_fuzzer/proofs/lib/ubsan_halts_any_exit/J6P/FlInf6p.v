(*         P2-B: J6U/FlInf6u.v bound to the plain image (               ). *)
(*           (Part D, unit E, 2026-10-26): the INFLATE part of example_flush's FlLibIfaceU.v / FlLibStmtU.v that the
   inflate call glue (J6U/ICall6, ICall6B) states itself with, bound to the dsl image (over J6U/FlGen6u.v: RS =
   Segs6u.s6u_segs, constants as AddrU table names). The entry and the two points around updatewindow's zalloc call are
   function-relative (inflate / updatewindow are MOVED between the efl and dsl builds: fdiff). FL_ISAFE keeps
   example_flush's configuration slice (LXS4: wrap 1 / 5, wbits 8..15 (E9; was 15), no dictionary): the J6U walks are specialised to it
   (see the 23:51Z coverage note). FlLibIfaceU / FlLibStmtU themselves are unchanged. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim StoreOk Frame Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 MemRel DSLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateRc InflateSync
     InflateInv InflateInvCall HarnessKit HarnessFacts HarnessSmallFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflCtx6p IRep6p FlGen6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflInvC.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition FL_A_INFLATE : Z := AddrP.f_inflate.
Definition FL_A_ZW      : Z := (addr! (AddrP.f_updatewindow + 0x4c)).
Definition FL_A_ZB      : Z := (addr! (AddrP.f_updatewindow + 0x50)).
Definition FL_IFR       : Z := 416.   (* P: INF_FRAME + INF_SCRATCH = 224 + 192 *)
Definition FL_ZWD       : Z := 272.   (* P: 224 + updatewindow's 48 *)

Definition IRANGES (q : iptrs) : Prop :=
  0 <= ip_p q /\ ip_p q + FL_ISTATE_N <= 2 ^ 63 /\ 0 <= ip_w q /\ ip_w q + FL_WIN_N <= 2 ^ 63.

Definition FL_IREP (m : word -> option byte) (q : iptrs) (s : inflate_state) : Prop :=
  ISREP6p m (ip_p q) (ip_strm q) (ip_w q) s /\ HEAD <= is_mode s <= SYNC /\ IRANGES q.

Definition FL_MSGA : Z -> Z := msg6p_addr.
Lemma FL_MSGA_null : FL_MSGA MSG_NULL = 0.
Proof. reflexivity. Qed.

Definition LXS4 (s : inflate_state) : Prop :=
  (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))   (* E10 (      ): + raw; E12: + gzip / auto-detect *)
  /\ ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23)   (* E9z (      ): + windowBits 0 before a header; E9: was = 15 *)
  /\ live_mode (is_mode s)
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ (is_flags s = -1 /\ is_wrap s = 0)
      \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))   (* E10: raw keeps -1; E12: gzip flags *)
  /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ bk_ok (is_mode s) (is_back s)
  /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).   (* E12 (      ): LX's FLAGS clause *)

Definition FL_ISAFE (s : inflate_state) (zc : ZCall) (f : Z) : Prop :=   (* E9p (      ): UIc (no binv_saved: inflatePrime), was UI *)
  UIc s /\ zcall_ok zc /\ LXS4 s /\ - 1 <= zs_msg (zc_strm zc) <= 27 /\ 0 <= f <= 6.
End FXG.
