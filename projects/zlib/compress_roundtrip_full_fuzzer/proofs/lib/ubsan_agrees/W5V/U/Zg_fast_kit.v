(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_fast_kit.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_fast_kit: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_FAST_HEAD : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x80)%Z).
Definition Z_FAST_HASH : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0xa8)%Z).
Definition Z_FAST_MTEST : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x184)%Z).
Definition Z_FAST_DIST : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x18c)%Z).
Definition Z_FAST_INS : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x2e0)%Z).
Definition Z_FAST_NOINS : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x3d0)%Z).
Definition Z_FAST_LMCALL : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x454)%Z).
Definition Z_FAST_LIT : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x464)%Z).
Definition Z_FAST_FBA : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x558)%Z).
Definition Z_FAST_AOUT : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x5d4)%Z).
Definition Z_FAST_TAIL : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x5f8)%Z).
Definition Z_FAST_FBB : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x618)%Z).
Definition Z_FAST_FINB : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x6c8)%Z).
Definition Z_FAST_SYMC : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x654)%Z).
Definition Z_FAST_FBC : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x65c)%Z).
Definition Z_FAST_FINC : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x730)%Z).
Definition Z_FAST_EPI : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x74c)%Z).
Definition Z_FAST_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflate_fast + 0x7a0)%Z).

Definition fast_frame (fj : list byte) (r : sregs) : list cell :=
  [CB 8 fj; C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition fastR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17
      (wz 4294967295) (wz 18446744073709551615) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz 261) (wz (18446744073709551615 - (dl_As L + 212)))
      (wz 3) (wz 32) (wz (dl_As L + 2504)) (wz (18446744073709551615 - (dl_As L + 2504))) x28 x29 x30 x31.

Definition FINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -112) (fast_frame fj r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -112)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Definition FK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Definition FKA (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 y10 y11 (wz (ds_strstart X)) y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_FBA) fc None m' (seg_rom usegs)).

Definition FKD (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_match_length X)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_DIST) fc None m' (seg_rom usegs)).

Definition FKL (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) (hh : Z) : Prop :=
  forall (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 y10 (wz hh) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_LMCALL) fc None m' (seg_rom usegs)).

Definition FKret (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz code) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_EPI) fc None m' (seg_rom usegs)).

Lemma fst_prf : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma snd_prf : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.

(* 8-byte analogue of rw_cells_read_lo4 (U/Z_dkit): a C8 cell read as a full word *)
Lemma rw_cells_read_lo8 : forall m A cs k v a,
  rw_cells usegs m A cs -> cell_at cs k = Some (C8 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes usegs m a 8 = Some (le8 v).
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C8 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read usegs m A _ k 8 Hb).
  2:{ rewrite !length_app, length_le8, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite firstn_app, length_le8. change (8 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Ltac rd8 A FR k v :=
  let RD := fresh "RD" in
  pose proof (rw_cells_read_lo8 _ _ _ k v (wa (A + Z.of_nat k)) FR ltac:(cells_cbv; reflexivity) eq_refl) as RD.

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma fast_epi : forall (dF : deflate_state) (code : Z), FKret L flush rest0 lo r fj F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof using CTX.
  intros dF code. unfold FKret. intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI). unfold fast_frame in FR. unfold Z_FAST_EPI.
  pose proof (slow_din L inp rest0 lo r me CTX m' MU) as DIN. unfold slow_W in MU.
  pose proof (sc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  unfold fastR. cbn [mkR reg_get]. rd8 (bv_unsigned (r_sp r) + -112) FR 104%nat (r_ra r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 96%nat (r_s0 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 88%nat (r_s1 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 80%nat (r_s2 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 72%nat (r_s3 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 64%nat (r_s4 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 56%nat (r_s5 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 48%nat (r_s6 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 40%nat (r_s7 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 32%nat (r_s8 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 24%nat (r_s9 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 16%nat (r_s10 r). zs. rd8 (bv_unsigned (r_sp r) + -112) FR 8%nat (r_s11 r). zs. zs. zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.
