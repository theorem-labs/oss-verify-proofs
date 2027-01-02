(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* w5u-carry (       ): U/Zg_defl_entry.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_bt_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_defl_entry: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition wrapP (P : Prop) : Prop := P.

Section ENTRYG.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.

Lemma defl_entryg : forall (Q : machine_state -> Prop) (d : deflate_state) (flush : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  DREP me L d -> dout me L rest0 (ds_strm d) -> Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  stk usegs me lo (bv_unsigned (r_sp r)) -> mem_inv usegs me ->
  (ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666) -> 0 <= flush <= 5 ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_next_in (ds_strm d) <= zlength inp ->

  (ds_status d = 666 /\ flush <> 4 ->
   forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (m' : mem),
     DINV L rest0 lo r me (fst (err_return d Z_STREAM_ERROR)) m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 (wz (-2)) y13 y14 y15 y16 y17 y18
                          (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs))) ->

  (~ (ds_status d = 666 /\ flush <> 4) ->
   forall (y1 y5 y6 y7 y12 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     DINV L rest0 lo r me d m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) (wz (dl_S L)) (wz flush) y12 (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) y15 y16 y17
                          (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec)%Z)) fc None m' (seg_rom usegs))) ->
  evt usegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                  F (wz Z_DEFLATE_PC) fc None me (seg_rom usegs)).
Proof using CTX.
  intros until t6. intros DR DOUT ROOM STK MI HST HFL RAI RNI KERR KOK.
  pose proof DR as DR0.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  assert (SPL : lo <= bv_unsigned (r_sp r) + -56 <= bv_unsigned (r_sp r)) by lia.
  pose proof (proj1 (stk_split _ _ _ _ _ STK SPL)) as STK56.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA.
  pose proof (lo_S L LAY) as LSS. pose proof (lo_s L LAY) as LSA. destruct LSA as (_ & LSAm & _).
  assert (AA : Z.land (dl_As L) 7 = 0) by (al8 (dl_As L); lia).
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0. destruct IOo as (IOa & IOb & IOc).
  pose proof (unbox _ ROOM) as RM0.
  unfold Z_DEFLATE_PC. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  pose proof (munch_refl (defl_W L rest0 lo r) me) as MU. unfold defl_W in MU. pose proof (wmono_refl usegs me) as WM.
  pose proof (munch_refl [(lo, bv_unsigned (r_sp r))] me) as MUf. pose proof (wmono_refl usegs me) as WMf.
  zstep. carve_frame 64%nat STK.
  do 7 zs.
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; [exfalso; lia|].
  assert (AL : Z.land (dl_S L) 7 = 0) by (al8 (dl_S L); lia).
  zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  2: { exfalso; apply K2; exact AL. }
  zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia|].
  do 2 zs. name_mem mP.
  if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia; [exfalso; lia|].
  zs. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia; [exfalso; lia|].
  zs. zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  2: { exfalso; apply K6; exact AA. }
  zs. zstep. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia; [exfalso; apply K7; reflexivity|].
  assert (DRP : DREP mP L d).
  { apply (DREP_agree me mP L d DR0).
    - eapply ag_blocks_munch; [exact LAY1| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
    - apply (agree_on_of_munch [(lo, bv_unsigned (r_sp r))]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
  assert (DOUTP : dout mP L rest0 (ds_strm d)) by (apply (dout_munch _ me mP L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
  assert (FR2 : rw_cells usegs mP (bv_unsigned (r_sp r) + -56) (defl_frame r)).
  { eapply (proj2 (rw_cells_split2 mP _ [CB 8 _] (defl_frame r) (bv_unsigned (r_sp r) + -56) FR _)).
    all: cbn [cells_size]; lia. }
  assert (SIP : DINV L rest0 lo r me d mP).
  { split; [exact DRP|]. split; [exact DOUTP|]. split; [exact ROOM|]. split; [exact FR2|]. split; [exact STK56|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  assert (RST : 0 <= ds_status d < 1000) by lia.
  assert (RLP : relro_clean mP) by (apply (defl_relro L inp rest0 lo r me CTX); unfold defl_W; exact MU).
  destruct (errmsg_cells _ RLP) as [GOTE TABE]. unfold Z_GOT_ERRMSG in GOTE. unfold Z_ERRMSG, Z_ERRMSG_PTRS in TABE, GOTE. cbn [map] in TABE.
  destruct HST as [E|[E|E]]; rewrite E in *.
  - zs. zs. zs. zstep. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K8a; zify_cond K8a; rewrite ?unsigned_lit in K8a by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K8b; zify_cond K8b; rewrite ?unsigned_lit in K8b by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K10; zify_cond K10; rewrite ?unsigned_lit in K10 by lia.
    all: try (exfalso; lia).
    zs. zs. zstep. if_cases K11; zify_cond K11; rewrite ?unsigned_lit in K11 by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K12; zify_cond K12; rewrite ?unsigned_lit in K12 by lia.
    2: (zs; zstep; if_cases K13; zify_cond K13; rewrite ?unsigned_lit in K13 by lia).
    all: try (exfalso; lia).
    all: zs; zstep; if_cases K14; zify_cond K14; rewrite ?unsigned_lit in K14 by lia.
    all: try (exfalso; lia).
    all: try (eapply KOK; [intros [H _]; lia | exact SIP]).
    all: zs; zstep; if_cases K15; zify_cond K15; rewrite ?unsigned_lit in K15 by lia.
    all: try (exfalso; lia).
    all: eapply KOK; [intros [H _]; lia | exact SIP].
  - zs. zs. zs. zstep. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
    all: try (exfalso; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      let bs := eval vm_compute in (option.default [] (image_bytes usegs (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x3a0)%Z) 8)) in
      assert (MASK : ro_cells usegs mm (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x3a0)%Z) [CB (length bs) bs])
        by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
    cbn [length] in MASK.
    zs. zs. zs. zs. zstep. if_cases K9; zify_cond K9; rewrite ?unsigned_lit in K9 by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K10; zify_cond K10; rewrite ?unsigned_lit in K10 by lia.
    all: try (exfalso; lia).
    zs. zs. zstep. if_cases K11; zify_cond K11; rewrite ?unsigned_lit in K11 by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K12; zify_cond K12; rewrite ?unsigned_lit in K12 by lia.
    2: (zs; zstep; if_cases K13; zify_cond K13; rewrite ?unsigned_lit in K13 by lia).
    all: try (exfalso; lia).
    all: zs; zstep; if_cases K14; zify_cond K14; rewrite ?unsigned_lit in K14 by lia.
    all: try (exfalso; lia).
    all: try (eapply KOK; [intros [_ H4]; lia | exact SIP]).
    all: zs; zstep; if_cases K15; zify_cond K15; rewrite ?unsigned_lit in K15 by lia.
    all: try (exfalso; lia).
    all: eapply KOK; [intros [H _]; lia | exact SIP].
  - zs. zs. zs. zstep. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K8a; zify_cond K8a; rewrite ?unsigned_lit in K8a by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K10; zify_cond K10; rewrite ?unsigned_lit in K10 by lia.
    all: try (exfalso; lia).
    zs. zs. zstep. if_cases K11; zify_cond K11; rewrite ?unsigned_lit in K11 by lia.
    all: try (exfalso; lia).
    zs. zstep. if_cases K12; zify_cond K12; rewrite ?unsigned_lit in K12 by lia.
    2: (zs; zstep; if_cases K13; zify_cond K13; rewrite ?unsigned_lit in K13 by lia).
    all: try (exfalso; lia).
    all: zs; zstep; if_cases K14; zify_cond K14; rewrite ?unsigned_lit in K14 by lia.
    all: try (exfalso; lia).
    all: try (eapply KOK; [intros [_ H4]; lia | exact SIP]).
    all: zs; zstep; if_cases K15; zify_cond K15; rewrite ?unsigned_lit in K15 by lia.
    all: try (exfalso; lia).
    all: assert (DJS : bv_unsigned (r_sp r) <= dl_S L) by lia.
    all: assert (FRK : wrapP (rw_cells usegs mP (bv_unsigned (r_sp r) + -56) (defl_frame r))) by (unfold wrapP; exact FR2).
    all: (clear MUf WMf ZS GA; destruct DRP as [ZSP STP]; open_zs ZSP; pose proof (munch_refl [(dl_S L, dl_S L + 112)] mP) as MUg; pose proof (wmono_refl usegs mP) as WMg).
    (* 666 with flush <> 4: the error exit, on every goal that reaches         *)
    all: (zs; zs; zs; zstep; if_cases K16; zify_cond K16; rewrite ?unsigned_lit in K16 by lia).
    all: try (exfalso; lia).
    all: (zs; zs; name_mem mE; zs).
    all: (eapply (KERR ltac:(lia)); split; [split|];
      [ (unfold err_return, Z_STREAM_ERROR, MSG_ERR; cbn [fst]; cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double];
         do 4 eexists; unfold zs_call_cells, zs_priv_cells; cbn [app]; dsred; close_cells ZSP)
      | (apply DST_set_strm; [intros HB; exact HB|]; apply (DST_agree mP mE L d STP); eapply ag_blocks_munch; [exact LAY1| exact MUg| exact WMg| | | | |]; cbn [disjoint_from]; slia)
      | (split; [unfold err_return; cbn [fst]; dsred; apply (dout_munch _ mP mE L rest0 _ DOUTP ROOM MUg WMg); cbn [disjoint_from]; slia|];
         split; [unfold err_return; cbn [fst]; dsred; exact ROOM|];
         split; [unfold wrapP in FRK; eapply rw_cells_transport; [exact FRK | exact MUg | exact WMg | cbn [disjoint_from]; unfold defl_frame; cbn [cells_size csize map app length]; slia]|];
         split; [first [exact STK | exact STK56 | eassumption]|];
         split; [exact MU|];
         split; [exact WM| eassumption]) ]).
  Unshelve. all: (cbn [cells_size csize length firstn]; try lia; try reflexivity).
Qed.
End ENTRYG.
