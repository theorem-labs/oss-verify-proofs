(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                    md5                                  *)
(* w5u-carry (       ): U/Z_defl_kit.v, source md5                                 , mover md5                                  *)
                                                  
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
(* kr_t_Z_defl_kit: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_DEFL_EPI : Z := (symaddr (Symbols.Ubsan.s_deflate + 0xf28)%Z).
Definition Z_DEFL_LF : Z := (symaddr (Symbols.Ubsan.s_deflate + 0xf1c)%Z).
Definition Z_DEFL_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflate + 0x1224)%Z).
Definition Z_DEFL_DISP : Z := (symaddr (Symbols.Ubsan.s_deflate + 0x150)%Z).
Definition Z_PUTSHORTMSB : Z := (symaddr Symbols.Ubsan.s_putShortMSB).

(* 1.4: deflate saves ra, s0..s5 only (frame 64, the s6 slot at sp+0 is gone): 7 cells at sp-56; the unused 8 bytes at sp-64 stay stack. *)
Definition defl_frame (r : sregs) : list cell :=
  [C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition defl_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
   (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Record defl_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctx {
  dc_lo : lo <= bv_unsigned (r_sp r) - Z_DEFLATE_IN_STACK;
  dc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dc_lay : dlay_ok L;
  dc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  dc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  dc_relro : relro_clean me;
  dc_din : din me L inp }.

Definition DINV (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -56) (defl_frame r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -56)
  /\ munch (defl_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Definition deflR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_S L)) x10 x11 x12 x13 x14 x15 x16 x17 (wz flush)
      (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.

Definition DKE (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w y13 y14 y15 y16 y17 y18
                         (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs)).

Definition DK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

Definition DKB (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 (wz (ds_status X)) y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz Z_DEFL_DISP) fc None m' (seg_rom usegs)).

Definition DKL (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  DK L flush rest0 lo r F fc me Q Z_DEFL_LF X.

Definition DKS (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

Definition defl_post_gen (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (dF : deflate_state) (w : word) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom usegs)
    /\ munch (defl_W L rest0 lo r) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned (r_sp r))
    /\ DREP m' L dF /\ din m' L inp /\ dout m' L rest0 (ds_strm dF).

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

Lemma lf_le4_len : length (le4 (wz (-1))) = 4%nat.
Proof. unfold le4. apply length_Z_to_le_bytes. Qed.

Lemma lf_zof76 : Z.of_nat 76 = 76.
Proof. reflexivity. Qed.

Lemma lf_munch : forall (L : dlay) (m' : mem), dlay_ok L ->
  munch [(dl_As L + 76, dl_As L + 80)] m' (write_to_mem m' (wa (dl_As L + Z.of_nat 76)) (le4 (wz (-1)))).
Proof.
  intros L m' LAY x OUT. rewrite lf_zof76 in *. cbn [outside] in OUT. destruct OUT as [OUT _].
  pose proof (lo_s L LAY) as (B0 & _ & B2 & _).
  assert (HB1 : (0 <= dl_As L + 76)%Z) by lia.
  assert (HB2 : (dl_As L + 76 + Z.of_nat (length (le4 (wz (-1)))) <= 2^64)%Z) by (rewrite lf_le4_len; lia).
  rewrite (write_to_mem_spec (le4 (wz (-1))) m' (dl_As L + 76) x HB1 HB2).
  rewrite lf_le4_len.
  destruct (Z.leb (dl_As L + 76) (bv_unsigned x)) eqn:E1; [| reflexivity].
  destruct (Z.ltb (bv_unsigned x) (dl_As L + 76 + Z.of_nat 4)) eqn:E2; [| reflexivity].
  exfalso. apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply OUT. lia.
Qed.

Lemma dinv_lf : forall (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (me m' : mem) (X : deflate_state)
    (nin : Z) (h1 h2 h3 h4 h5 : list byte),
  dlay_ok L -> dlay_below L lo (bv_unsigned (r_sp r)) -> dio_sep L nin (Z.of_nat (length rest0)) lo ->
  lo <= bv_unsigned (r_sp r) - 56 ->
  DINV L rest0 lo r me X m' ->
  rw_cells usegs m' (dl_As L) (dsA_cells L X h1 h2 h3 h4 h5) ->
  store_ok usegs m' (wa (dl_As L + Z.of_nat 76)) 4 = true ->
  DINV L rest0 lo r me (set_last_flush X (-1)) (write_to_mem m' (wa (dl_As L + Z.of_nat 76)) (le4 (wz (-1)))).
Proof.
  intros L rest0 lo r me m' X nin h1 h2 h3 h4 h5 LAY BEL IO HLO DI RA SOK.
  rewrite lf_zof76 in *.
  unfold DINV in DI |- *.
  destruct DI as ((DZ & DST0) & DO & BOX & FR & STK & MU & WM & MI).
  destruct DST0 as [SA SB SC SD SLT SDT SBT SBLC SHEAP SDEP SWIN SPREV SHEAD SPEND SLENS SLAY].
  destruct BEL as (_ & BL1 & _ & _ & _ & _ & _).
  pose proof (lo_s L LAY) as (B0 & _ & B2 & _).
  pose proof (lo_w L LAY) as (W0 & _ & W2 & _).
  pose proof (lo_p L LAY) as (P0 & _ & P2 & _).
  pose proof (lo_h L LAY) as (H0 & _ & H2 & _).
  pose proof (lo_b L LAY) as (BB0 & _ & BB2 & _).
  pose proof (lo_S L LAY) as (LS0 & _ & LS1).
  pose proof (lo_Ss L LAY) as LSS. unfold apart in LSS.
  pose proof (lo_sw L LAY) as LSW. unfold apart in LSW.
  pose proof (lo_sp L LAY) as LSP. unfold apart in LSP.
  pose proof (lo_sh L LAY) as LSH. unfold apart in LSH.
  pose proof (lo_sb L LAY) as LSB. unfold apart in LSB.
  pose proof (io_os _ _ _ _ IO) as IOS. unfold apart in IOS.
  pose proof (io_no _ _ _ _ IO) as (NO0 & NO1 & NO2).
  assert (LEN : length (le4 (wz (-1))) = 4%nat) by apply lf_le4_len.
  set (m2 := write_to_mem m' (wa (dl_As L + Z.of_nat 76)) (le4 (wz (-1)))) in *.
  assert (MW2 : munch [(dl_As L + 76, dl_As L + 80)] m' m2) by exact (lf_munch L m' LAY).
  assert (WM2 : wmono usegs m' m2) by (apply (wmono_write usegs m' m' _ _ (wmono_refl usegs m'))).
  assert (SOK4 : store_ok usegs m' (wa (dl_As L + Z.of_nat 76)) (length (le4 (wz (-1)))) = true) by (rewrite LEN; exact SOK).
  (* memory invariant and the rest of the frame *)
  assert (MI2 : mem_inv usegs m2) by exact (mem_inv_store usegs m' _ _ MI SOK4).
  assert (SZ : Z.of_nat (cells_size (defl_frame r)) = 56) by (unfold defl_frame; vm_compute; reflexivity).
  pose proof FR as FR0. destruct FR0 as [_ (F0 & F1 & _)].
  rewrite SZ in F1.
  assert (AGF : agree_on (bv_unsigned (r_sp r) + -56) (bv_unsigned (r_sp r) + -56 + Z.of_nat (cells_size (defl_frame r))) m' m2).
  { rewrite SZ. eapply agree_on_munch; [exact MW2 | exact WM2 | lia | lia | cbn [disjoint_from]; split; [lia | exact I]].
  }
  assert (AGI : agree_on (dl_As L + 212) (dl_As L + 5968) m' m2).
  { eapply agree_on_munch; [exact MW2 | exact WM2 | lia | lia | cbn [disjoint_from]; split; [lia | exact I]].
  }
  assert (AGS : agree_on (dl_S L) (dl_S L + 112) m' m2).
  { eapply agree_on_munch; [exact MW2 | exact WM2 | lia | lia | cbn [disjoint_from]; split; [lia | exact I]].
  }
  assert (AGW : agree_on (dl_Aw L) (dl_Aw L + 65536) m' m2).
  { eapply agree_on_munch; [exact MW2 | exact WM2 | lia | lia | cbn [disjoint_from]; split; [lia | exact I]].
  }
  assert (AGP : agree_on (dl_Ap L) (dl_Ap L + 65536) m' m2).
  { eapply agree_on_munch; [exact MW2 | exact WM2 | lia | lia | cbn [disjoint_from]; split; [lia | exact I]].
  }
  assert (AGH : agree_on (dl_Ah L) (dl_Ah L + 65536) m' m2).
  { eapply agree_on_munch; [exact MW2 | exact WM2 | lia | lia | cbn [disjoint_from]; split; [lia | exact I]].
  }
  assert (AGB : agree_on (dl_Ab L) (dl_Ab L + 65536) m' m2).
  { eapply agree_on_munch; [exact MW2 | exact WM2 | lia | lia | cbn [disjoint_from]; split; [lia | exact I]].
  }
  split.
  - split.
    + eapply dzs_agree; [exact DZ | exact AGS].
    + unfold DST. constructor.
      * unfold dsA. exists h1, h2, h3, h4, h5.
        assert (CELL : cell_at (dsA_cells L X h1 h2 h3 h4 h5) 76 = Some (C4 (wz (ds_last_flush X)))) by (cells_cbv; reflexivity).
        assert (RA2 : rw_cells usegs m2 (dl_As L) (cell_upd (dsA_cells L X h1 h2 h3 h4 h5) 76 (C4 (wz (-1))))).
        { exact (rw_cells_write usegs m' (dl_As L) _ 76 (C4 (wz (ds_last_flush X))) (C4 (wz (-1))) RA CELL eq_refl I). }
        assert (EQC : dsA_cells L (set_last_flush X (-1)) h1 h2 h3 h4 h5 = cell_upd (dsA_cells L X h1 h2 h3 h4 h5) 76 (C4 (wz (-1)))) by reflexivity.
        rewrite EQC. exact RA2.
      * eapply dsB_agree; [exact SB | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply dsC_agree; [exact SC | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply dsD_agree; [exact SD | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply dlt_agree; [exact SLT | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply ddt_agree; [exact SDT | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply dbt_agree; [exact SBT | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply dblc_agree; [exact SBLC | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply dheap_agree; [exact SHEAP | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply ddep_agree; [exact SDEP | eapply agree_on_sub; [exact AGI | lia | lia]].
      * eapply dwin_agree; [exact SWIN | exact AGW].
      * eapply dprev_agree; [exact SPREV | exact AGP].
      * eapply dhead_agree; [exact SHEAD | exact AGH].
      * eapply dpend_agree; [exact SPEND | exact AGB].
      * destruct SLENS as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13].
        constructor; [exact L1 | exact L2 | exact L3 | exact L4 | exact L5 | exact L6 | exact L7 | exact L8 | exact L9 | exact L10 | exact L11 | exact L12 | exact L13].
      * exact SLAY.
  - split.
    + unfold dout in *. eapply u8arr_agree; [exact DO |].
      assert (BOXP : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (destruct BOX as [BP]; exact BP).
      assert (OL : length (outv rest0 (ds_strm (set_last_flush X (-1)))) = length rest0) by (apply outv_length; exact BOXP).
      rewrite OL.
      eapply agree_on_munch; [exact MW2 | exact WM2 | lia | lia | cbn [disjoint_from]; split; [lia | exact I]].
    + split; [exact BOX|].
      split.
      * eapply rw_cells_agree; [exact FR | exact AGF].
      * split.
        -- eapply stk_transport_disjoint; [exact STK | exact MW2 | exact WM2 | cbn [disjoint_from]; split; [lia | exact I]].
        -- split.
           ++ intros x OUT. pose proof OUT as OUT0. unfold defl_W in OUT. cbn [outside] in OUT.
              destruct OUT as (_ & _ & H3 & _).
              assert (OW : outside [(dl_As L + 76, dl_As L + 80)] (bv_unsigned x)).
              { cbn [outside]. split; [intro HH; apply H3; lia | exact I]. }
              exact (eq_trans (MW2 x OW) (MU x OUT0)).
           ++ split.
              ** intros y H. apply WM2. apply WM. exact H.
              ** exact MI2.
Qed.

Section DKIT.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.

Lemma defl_din : forall m, munch (defl_W L rest0 lo r) me m -> din m L inp.
Proof using CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold defl_W. cbn [disjoint_from]. rewrite zb8_length.
  below_open BEL. pose proof IO as I0. io_open I0. unfold zlength in *.
  pose proof (io_is _ _ _ _ IO) as J1. pose proof (io_iw _ _ _ _ IO) as J2. pose proof (io_ip _ _ _ _ IO) as J3.
  pose proof (io_ih _ _ _ _ IO) as J4. pose proof (io_ib _ _ _ _ IO) as J5. pose proof (io_io _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.

Lemma defl_relro : forall m, munch (defl_W L rest0 lo r) me m -> relro_clean m.
Proof using CTX inp.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  eapply relro_clean_munch; [exact RELRO| exact MU|]. unfold defl_W, RELRO_LO, RELRO_HI. cbn [disjoint_from].
  below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (lo_s L LAY) as (_ & _ & _ & Is). pose proof (lo_w L LAY) as (_ & _ & _ & Iw). pose proof (lo_p L LAY) as (_ & _ & _ & Ip).
  pose proof (lo_h L LAY) as (_ & _ & _ & Ih). pose proof (lo_b L LAY) as (_ & _ & _ & Ib). pose proof (io_img _ _ _ _ IO) as Io.
  repeat split; lia.
Qed.

Lemma defl_epi : forall (dF : deflate_state) (w12 : word)
    (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (m' : mem),
  DINV L rest0 lo r me dF m' ->
  evt usegs (defl_post_gen r F fc L dF w12 inp rest0 lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w12 y13 y14 y15 y16 y17 y18 (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs)).
Proof using CTX.
  intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI). unfold defl_frame in FR. unfold Z_DEFL_EPI.
  pose proof (defl_din m' MU) as DIN.
  pose proof (dc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  do 9 zs. release_frame FR STK (bv_unsigned (r_sp r)).
  zs.
  apply evt_done. unfold defl_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.

Lemma lf_bytes : Z_to_le_bytes 4 (bv_unsigned (low32 (wz (-1)))) = le4 (wz (-1)).
Proof.
  assert (A1 : bv_unsigned (low32 (wz (-1))) = 4294967295) by (vm_compute; reflexivity).
  assert (A2 : bv_unsigned (wz (-1)) = 18446744073709551615) by (vm_compute; reflexivity).
  unfold le4. rewrite A1, A2.
  rewrite <- (Z_to_le_bytes_mod 4 18446744073709551615 32) by (cbn; lia).
  try (f_equal; vm_compute; reflexivity).
Qed.

Lemma defl_lf : forall (flush : Z) (Q : machine_state -> Prop) (X : deflate_state),
  DKE L rest0 lo r F fc me Q (wz 0) (set_last_flush X (-1)) -> DKL L flush rest0 lo r F fc me Q X.
Proof using CTX inp.
  intros flush Q X H. unfold DKE in H. unfold DKL, DK.
  intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' DI.
  pose proof DI as DI0.
  unfold DINV in DI.
  destruct DI as ((DZ & DST0) & DO & BOX & FR & STK & MU & WM & MI).
  pose proof (st_A _ _ _ _ DST0) as SA. unfold dsA in SA. destruct SA as (h1 & h2 & h3 & h4 & h5 & RA).
  pose proof (dc_lay _ _ _ _ _ _ CTX) as LAY.
  pose proof (dc_bel _ _ _ _ _ _ CTX) as BEL.
  pose proof (dc_io _ _ _ _ _ _ CTX) as IO.
  pose proof (dc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  assert (HLO : lo <= bv_unsigned (r_sp r) - 56) by lia.
  assert (CELL : cell_at (dsA_cells L X h1 h2 h3 h4 h5) 76 = Some (C4 (wz (ds_last_flush X)))) by (cells_cbv; reflexivity).
  assert (SOK : store_ok usegs m' (wa (dl_As L + Z.of_nat 76)) 4 = true)
    by exact (rw_cells_store_ok_at usegs m' (dl_As L) (dsA_cells L X h1 h2 h3 h4 h5) 76 (C4 (wz (ds_last_flush X))) 4 (wa (dl_As L + Z.of_nat 76)) RA CELL eq_refl eq_refl).
  zs. zs.
  pose proof (lo_s L LAY) as (B0 & _ & B2 & _).
  assert (E8 : reg_get (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) 8 = wz (dl_As L)) by reflexivity.
  assert (EA : wz (bv_unsigned (reg_get (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) 8) + 76)
               = wa (dl_As L + Z.of_nat 76)).
  { rewrite E8, unsigned_lit by lia. unfold wa. reflexivity. }
  assert (SOK' : store_ok usegs m' (wz (bv_unsigned (reg_get (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) 8) + 76)) 4 = true)
    by (rewrite EA; exact SOK).
  zs.
  rewrite EA. try rewrite lf_bytes.
  eapply H.
  exact (dinv_lf L rest0 lo r me m' X (zlength inp) h1 h2 h3 h4 h5 LAY BEL IO HLO DI0 RA SOK).
Qed.

End DKIT.

Lemma rd_skipn_len_app : forall (X Y : list byte), skipn (length X) (X ++ Y) = Y.
Proof. induction X as [|x X IH]; intros Y; cbn; [reflexivity | apply IH]. Qed.
Lemma rd_firstn2_le8 : forall (v : word) (Y : list byte), firstn 2 (le8 v ++ Y) = le2 v.
Proof. intros v Y. unfold le8, le2, word_to_le_bytes. cbn [Z_to_le_bytes firstn app]. reflexivity. Qed.

Lemma rw_cells_read_lo2 : forall m A cs k v a,
  rw_cells usegs m A cs -> cell_at cs k = Some (C8 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes usegs m a 2 = Some (le2 v).
Proof.
  intros m A cs k v a RC CA Ea. subst a.
  destruct RC as [[WF BA] _].
  destruct (cell_at_split _ _ _ (C8 v) CA) as (pre & post & Ecs & Hsz & _).
  rewrite Ecs in WF, BA.
  apply cells_wf_app in WF. destruct WF as [Wpre _].
  rewrite cells_bytes_app in BA. cbn [cells_bytes cbytes] in BA.
  assert (LP : length (cells_bytes pre) = k) by (rewrite cells_bytes_length by exact Wpre; exact Hsz).
  pose proof (bytes_at_ov_read usegs m A _ k 2 BA ltac:(rewrite !app_length, LP, length_le8; lia)) as R.
  rewrite R. f_equal. rewrite <- LP. rewrite rd_skipn_len_app. apply rd_firstn2_le8.
Qed.
Ltac rd_lo2 H kn :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C8 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          pose proof (rw_cells_read_lo2 m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
      end
  end.

Lemma swrap_mod_aux : forall (n : N) x k, 0 <= k <= Z.of_N n -> (bv_swrap n x) mod 2^k = x mod 2^k.
Proof.
  intros n x k Hk. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  set (M := 2 ^ Z.of_N n). set (h := M / 2).
  assert (HM : M = 2^(Z.of_N n - k) * 2^k) by (unfold M; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Hk2 : 0 < 2^k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hr : 0 < 2^(Z.of_N n - k)) by (apply Z.pow_pos_nonneg; lia).
  assert (HMp : 0 < M) by (rewrite HM; apply Z.mul_pos_pos; assumption).
  pose proof (Z.div_mod (x + h) M ltac:(lia)) as D.
  replace ((x + h) mod M - h) with (x + (- ((x + h) / M) * 2^(Z.of_N n - k)) * 2^k).
  - apply Z.mod_add. lia.
  - rewrite HM in D at 1. set (q := (x + h) / M) in *. set (r := 2^(Z.of_N n - k)) in *. set (t := 2^k) in *. clearbody q r t. lia.
Qed.

Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof. intros z. apply (swrap_mod_aux 32%N z 32). cbn. lia. Qed.

Definition Z_GOT_ERRMSG : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x58)%Z).
Definition Z_ERRMSG : Z := (symaddr Symbols.Ubsan.s_z_errmsg).

Lemma errmsg_cells : forall m, relro_clean m ->
  rw_cells usegs m Z_GOT_ERRMSG [C8 (wz Z_ERRMSG)]
  /\ rw_cells usegs m Z_ERRMSG (map (fun p => C8 (wz p)) Z_ERRMSG_PTRS).
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold Z_GOT_ERRMSG, Z_ERRMSG, Z_ERRMSG_PTRS. cbn [map].
  split.
  - pose (cs := [C8 (wz (symaddr Symbols.Ubsan.s_z_errmsg))]).
    apply (InitMem.rw_cells_recast usegs m (symaddr (Symbols.Ubsan.Sec.s_got + 0x58)%Z) [CB 8 (cells_bytes cs)] cs).
    + apply (InitMem.rw_cells_image0 usegs m (symaddr (Symbols.Ubsan.Sec.s_got + 0x58)%Z) (cells_bytes cs)).
      * intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
      * vm_compute. reflexivity.
      * lia.
      * change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
    + cbn. repeat split; exact I.
    + vm_compute. reflexivity.
    + reflexivity.
  - pose (cs := [C8 (wz 66501); C8 (wz 66959); C8 (wz 66375); C8 (wz 66609); C8 (wz 66480); C8 (wz 66266); C8 (wz 66676); C8 (wz 66663); C8 (wz 66854); C8 (wz 66375)]).
    apply (InitMem.rw_cells_recast usegs m (symaddr Symbols.Ubsan.s_z_errmsg) [CB 80 (cells_bytes cs)] cs).
    + apply (InitMem.rw_cells_image0 usegs m (symaddr Symbols.Ubsan.s_z_errmsg) (cells_bytes cs)).
      * intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 80 in Ha. lia.
      * vm_compute. reflexivity.
      * lia.
      * change (Z.of_nat (length (cells_bytes cs))) with 80. lia.
    + cbn. repeat split; exact I.
    + vm_compute. reflexivity.
    + reflexivity.
Qed.

Definition Z_CFG_TABLE : Z := (symaddr Symbols.Ubsan.s_configuration_table).
Definition Z_CFG6_FUNC : Z := (symaddr (Symbols.Ubsan.s_configuration_table + 0x68)%Z).

