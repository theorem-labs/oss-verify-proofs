(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                    md5                                  *)
(* w5u-carry (       ): U/Zg_sto_kit.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_kit: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_HEAD : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0xa8)%Z).
Definition Z_STO_LATCH : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0xa4)%Z).
Definition Z_STO_BREAK : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x370)%Z).
Definition Z_STO_LASTT : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x4b4)%Z).
Definition Z_STO_FILL : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x508)%Z).
Definition Z_STO_FIN2 : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x60c)%Z).
Definition Z_STO_EPIBU : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x748)%Z).
Definition Z_STO_EPI : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x750)%Z).
Definition Z_STO_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x7b8)%Z).

(* 1.4: sp+0 holds flush itself (sd a1,0(sp) at entry) *)
Definition sto_frame (flush : Z) (r : sregs) : list cell :=
  [C8 (wz flush);
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Lemma sto_c26 : forall flush, 0 <= flush <= 5 ->
  Z.b2z (0 <? flush mod 18446744073709551616) = (if flush =? 0 then 0 else 1)
  /\ Z.b2z ((flush + -4) mod 18446744073709551616 <? 1) = (if flush =? Z_FINISH then 1 else 0).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; split; reflexivity.
Qed.

Definition sto_W := slow_W.

(* 1.4 register roles: s0 = As, s5 = As + 5928, s6 = (flush == 4), s7 = ai0, s8 = 32768, s9 = (flush <> 0),
   s10 = 65535, s11 = 65534; s1 (x9), s2 (x18), s4 (x20) are scratch, s3 (x19) = lz. *)
Definition stoR (L : dlay) (flush ai0 lz : Z) (r : sregs) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz lz)
      x20 (wz (dl_As L + 5928)) (wz (if flush =? Z_FINISH then 1 else 0)) (wz ai0) (wz 32768) (wz (if flush =? 0 then 0 else 1))
      (wz 65535) (wz 65534) x28 x29 x30 x31.

Record sto_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkStoCtx {
  tc_lo : lo <= bv_unsigned (r_sp r) - Z_STORED_STACK;
  tc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tc_lay : dlay_ok L;
  tc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  tc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  tc_din : din me L inp }.

Definition STOINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -112) (sto_frame flush r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -112)
  /\ munch (sto_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Definition TK (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoR L flush ai0 lz r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Definition TK10 (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (v : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoR L flush ai0 lz r y1 y5 y6 y7 y9 (wz v) y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Definition TK11 (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoR L flush ai0 lz r y1 y5 y6 y7 y9 y10 (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Section KIT.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.

Lemma sto_din : forall m, munch (sto_W L rest0 lo r) me m -> din m L inp.
Proof using CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO DIN]. unfold Z_STORED_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold sto_W, slow_W. cbn [disjoint_from]. rewrite zb8_length.
  below_open BEL. pose proof IO as I0. io_open I0. unfold zlength in *.
  pose proof (io_is _ _ _ _ IO) as J1. pose proof (io_iw _ _ _ _ IO) as J2. pose proof (io_ip _ _ _ _ IO) as J3.
  pose proof (io_ih _ _ _ _ IO) as J4. pose proof (io_ib _ _ _ _ IO) as J5. pose proof (io_io _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.

Lemma sto_epi : forall (lz : Z) (dF : deflate_state) (code : Z),
  TK10 L flush ai0 lz rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) Z_STO_EPI code dF.
Proof using CTX.
  intros lz dF code. unfold TK10. intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI).
  unfold sto_frame in FR. unfold Z_STO_EPI, stoR.
  pose proof (sto_din m' MU) as DIN. unfold sto_W, slow_W in MU.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  do 13 zs.
  release_frame FR STK (bv_unsigned (r_sp r)). zs. zs.
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.
