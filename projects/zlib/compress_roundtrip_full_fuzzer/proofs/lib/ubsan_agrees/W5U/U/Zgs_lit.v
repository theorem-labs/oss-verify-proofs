(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* w5u-carry (       ): U/Zgs_lit.v, source md5                                 , mover md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zgs_lit: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac nullk H :=
  exfalso;
  lazymatch type of H with
  | Z.lxor (Z.b2z (0 <? ?b)) (Z.b2z (?p <? 1)) = 0 =>
      assert (E1 : (0 <? b) = true) by (apply Z.ltb_lt; lia);
      assert (E2 : (p <? 1) = false) by (apply Z.ltb_ge; lia);
      rewrite E1, E2 in H; cbn in H; discriminate H
  end.

Section LIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Ltac sym_step := zs; zs.
Ltac sym_guards := zstep; zstep; zs; gF; zstep; zstep; zstep; gX; gF.

Lemma slow_tlit : forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  SINV L flush rest0 lo r fj me X m ->
  strip_inv X -> 1 <= ds_strstart X -> ds_strstart X <= 65536 -> ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  (ds_sym_next X + 3 <> ds_sym_end X -> SK L flush rest0 lo r fj F fc me Q Z_SLOW_LTAIL (slit1 X)) ->
  (ds_sym_next X + 3 = ds_sym_end X -> SK L flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x580)%Z) (slit1 X)) ->
  evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x498)%Z)) fc None m (seg_rom usegs)).
Proof using CTX inp.
  intros Q X y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m.
  intros SI SS S1 S2 S3 S4 SK1 SK2.
  destruct SI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SS as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. open_pend Gpend. open_ct Glt.
  pose proof (ln_pend _ LENS) as Lpend. pose proof (ln_ltf _ LENS) as Lltf.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_W in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. zs. zs. zs. zs. zs.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { rewrite ?Z.mod_small in K1 by lia. exfalso; lia. }
  zs. zs. zs.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { rewrite ?Z.mod_small in K2 by lia. nullk K2. }
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { rewrite ?Z.mod_small in K3 by lia. exfalso; lia. }
  zs. zs.
  ld8 Gwin (ds_window X) 65536 (dl_Aw L) (ds_strstart X + -1) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart X + -1) ltac:(lia)) as Rc.
  remember (arr_get (ds_window X) (ds_strstart X + -1)) as c eqn:Ec.
  assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
  zs. zs. zs.
  zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { rewrite ?Z.mod_small in K4 by lia. exfalso; lia. }
  zs. zs. zs.
  zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { rewrite ?Z.mod_small in K5 by lia. nullk K5. }
  zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { rewrite ?Z.mod_small in K6 by lia. exfalso; lia. }
  pb_store Gpend (ds_pending_buf X) 65536 (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0) ltac:(reflexivity).
  zs. zs. zs. zs. zs.
  zstep. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  { rewrite ?Z.mod_small in K7 by lia. exfalso; lia. }
  zs. zs. zs.
  zstep. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { rewrite ?Z.mod_small in K8 by lia. nullk K8. }
  zstep. if_cases K9; zify_cond K9; rewrite ?unsigned_lit in K9 by lia.
  { rewrite ?Z.mod_small in K9 by lia. exfalso; lia. }
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) 65536 (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).
  zs. zs. zs. zs. zs.
  zstep. if_cases K10; zify_cond K10; rewrite ?unsigned_lit in K10 by lia.
  { rewrite ?Z.mod_small in K10 by lia. exfalso; lia. }
  zs. zs. zs.
  zstep. if_cases K11; zify_cond K11; rewrite ?unsigned_lit in K11 by lia.
  { rewrite ?Z.mod_small in K11 by lia. nullk K11. }
  zstep. if_cases K12; zify_cond K12; rewrite ?unsigned_lit in K12 by lia.
  { rewrite ?Z.mod_small in K12 by lia. exfalso; lia. }
  zs.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0))
    65536 (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).
  zstep. if_cases K13; zify_cond K13; rewrite ?unsigned_lit in K13 by lia.
  { rewrite ?Z.mod_small in K13 by lia. rewrite Z.shiftl_mul_pow2 in K13 by lia. rewrite ?Z.mod_small in K13 by lia. exfalso; lia. }
  zs.
  replace (wz (dl_As L + 212 + c ≪ 2)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * wrap8 c)
                (wz (arr_get (ds_dyn_ltree_fc X) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zs. zs. zs.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  name_mem mB.
  tr_groups MUf WMf.
  assert (SI' : SINV L flush rest0 lo r fj me (slit1 X) mB).
  { subst c. unfold slit1. cbv zeta. replace (ds_strstart X - 1) with (ds_strstart X + -1) by lia.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (SK1 ltac:(lia)). exact SI'.
  - eapply (SK2 ltac:(lia)). exact SI'.
Qed.
End LIT.
