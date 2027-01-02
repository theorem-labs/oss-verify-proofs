(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrInfMsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RoLitSAU.
Import ListNotations.
Open Scope Z_scope.



Definition gem_msg_roA (a : Z) (s : list Z) : Prop :=
  AddrAUS.img_lo <= a /\ a + Z.of_nat (length s) + 8 <= AddrAUS.seg1_lo.

 
Lemma gem_ro_constsA :
  0 <= AddrAUS.img_lo /\ AddrAUS.img_lo <= AddrAUS.seg1_lo /\ AddrAUS.seg1_lo + 0x1000 + 8 <= SHB
  /\ AddrAUS.img_lo mod 64 = 0 /\ (AddrAUS.seg1_lo + 0x1000) mod 64 = 0.
Proof. repeat split; first [apply Z.leb_le; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.

Section GemRoWinA.
  Context {rc : runConstT}.

 
Lemma gem_ro_asan_winA : forall (m : word -> option byte) (a n : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA m -> AddrAUS.img_lo <= a -> 0 <= n -> a + n <= AddrAUS.seg1_lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a n.
Proof.
  intros m a n (_ & W1 & _) A0 N0 A1.
  pose proof gem_ro_constsA as (C0 & C1 & C2 & C3 & C4).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [unfold amem_rng; left; lia|]. split; [lia|].
  exists AddrAUS.img_lo, (AddrAUS.seg1_lo + 0x1000).
  split; [exact C3|]. split; [exact C4|]. split; [lia|]. split; [lia|]. exact W1.
Qed.
End GemRoWinA.

 
Lemma gem_msg_ro_of_rowA : forall (a n : Z) (s : list Z),
  AddrAUS.img_lo <= a -> a + n + 7 <= AddrAUS.seg1_lo -> Z.of_nat (length s) + 1 <= n -> gem_msg_roA a s.
Proof. intros a n s H0 H1 H2. unfold gem_msg_roA. lia. Qed.

 
 
 
 
Definition gem_ro_lit_bA (p : Z * list Z) : bool :=
  (AddrAUS.img_lo <=? fst p) && (fst p + Z.of_nat (length (snd p)) + 8 <=? AddrAUS.seg1_lo).

 
Lemma gem_ro_lits_okA : forallb gem_ro_lit_bA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RoLitSAU.gz_ro_lits = true.
Proof. vm_compute. reflexivity. Qed.

 
Lemma gem_ro_lits_lenA : length OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RoLitSAU.gz_ro_lits = 15%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma gem_ro_lits_negctlA : gem_ro_lit_bA (AddrAUS.seg1_lo, []) = false.
Proof. vm_compute. reflexivity. Qed.

 
Lemma gem_ro_lits_roA : forall (a : Z) (s : list Z),
  In (a, s) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RoLitSAU.gz_ro_lits -> gem_msg_roA a s.
Proof.
  intros a s I. pose proof gem_ro_lits_okA as T. rewrite forallb_forall in T.
  specialize (T (a, s) I). unfold gem_ro_lit_bA in T. cbn [fst snd] in T.
  apply andb_true_iff in T as [T1 T2]. apply Z.leb_le in T1, T2. unfold gem_msg_roA. lia.
Qed.

 
 
 
Lemma gem_errmsg_roA :
  AddrAUS.img_lo <= AddrAUS.d_errmsgstr /\ AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr + 8 <= AddrAUS.seg1_lo.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Section GemClassesA.
  Context {rc : runConstT}.

Lemma gem_strerr_msgA : forall (m : word -> option byte) (a : Z) (s : list Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA m -> AddrAUS.d_errmsgstr <= a ->
  a + Z.of_nat (length s) + 1 <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
  gem_msg_roA a s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length s) + 1).
Proof.
  intros m a s G A0 A1. pose proof gem_errmsg_roA as (E0 & E1).
  split; [unfold gem_msg_roA; lia|].
  apply (gem_ro_asan_winA m a _ G); lia.
Qed.

 
 
 
Lemma gem_inf_rowA : forall c p, In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.MsgA.msgA_addrs c) ->
  exists n, 1 <= n /\ AddrAUS.img_lo <= p /\ p + n + 7 <= AddrAUS.seg1_lo.
Proof.
  intros c p I. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzErrInfMsgA.gem_msgA_rowsA c p I) as (n & _ & _ & N1 & L0 & L1 & _ & _).
  exists n. split; [exact N1|]. split; [exact L0 | exact L1].
Qed.

 
Lemma gem_row_msgA : forall (m : word -> option byte) (a n : Z) (s : list Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA m -> AddrAUS.img_lo <= a -> a + n + 7 <= AddrAUS.seg1_lo -> Z.of_nat (length s) + 1 <= n ->
  gem_msg_roA a s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length s) + 1).
Proof.
  intros m a n s G A0 A1 L. split; [exact (gem_msg_ro_of_rowA a n s A0 A1 L)|].
  apply (gem_ro_asan_winA m a _ G); lia.
Qed.

 
Lemma gem_ro_lits_msgA : forall (m : word -> option byte) (a : Z) (s : list Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA m -> In (a, s) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RoLitSAU.gz_ro_lits ->
  gem_msg_roA a s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length s) + 1).
Proof.
  intros m a s G I. pose proof (gem_ro_lits_roA a s I) as RR. split; [exact RR|].
  destruct RR as (R0 & R1). apply (gem_ro_asan_winA m a _ G); lia.
Qed.
End GemClassesA.
