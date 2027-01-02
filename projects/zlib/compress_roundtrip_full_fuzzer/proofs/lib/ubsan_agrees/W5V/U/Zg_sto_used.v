(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_sto_used.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_slide OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_readbuf OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_ole OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_head OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel
     RefDeflStored1 RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_used: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_APPEND : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x3f8)%Z).
Definition Z_STO_BS : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x4a8)%Z).




Lemma win_set_strstart : forall s v, ds_window (set_strstart s v) = ds_window s.
Proof. reflexivity. Qed.


Lemma hw_sl_fix : forall s, ds_high_water (sl_fix s) = ds_high_water s.
Proof. intros s. unfold sl_fix. destruct (ds_matches s <? 2); dsred; destruct (_ <? ds_insert _); dsred; reflexivity. Qed.

Lemma sl_fix_dec : forall s,
  sl_fix s = set_insert (set_matches s (if ds_matches s <? 2 then ds_matches s + 1 else ds_matches s))
                        (if ds_strstart s <? ds_insert s then ds_strstart s else ds_insert s).
Proof.
  intros s. unfold sl_fix. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s <? ds_insert s); destruct s; reflexivity.
Qed.

Ltac join_x20 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?Lt None (TNode (TNode ?A ?o4 (TNode (TNode TEmpty (Some _) TEmpty) ?o12 ?C)) ?o2 ?D)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode Lt None (TNode (TNode A o4 (TNode (TNode TEmpty (Some v) TEmpty) o12 C)) o2 D)) F (wz pcj) fc None m rom))
  end.

Lemma strm_sm : forall s v, ds_strm (set_matches s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma strm_sss : forall s v, ds_strm (set_strstart s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma strm_sw : forall s v, ds_strm (set_window s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma win_sm : forall s v, ds_window (set_matches s v) = ds_window s. Proof. reflexivity. Qed.

Ltac znorm H := repeat first [
    match type of H with context [sx32 (wz ?v)] => rewrite (Z_dkit.sx32_wz v) in H by lia end
  | match type of H with context [zx32 (wz ?v)] => rewrite (Z_dkit.zx32_wz v) in H by lia end
  | match type of H with context [bv_swrap 32 ?v] => rewrite (Z_dkit.bv_swrap32_id v) in H by lia end
  | match type of H with context [bv_unsigned (wz ?v)] => rewrite (unsigned_lit v) in H by lia end ].

Ltac gnorm := repeat first [
    match goal with |- context [sx32 (wz ?v)] => rewrite (Z_dkit.sx32_wz v) by lia end
  | match goal with |- context [zx32 (wz ?v)] => rewrite (Z_dkit.zx32_wz v) by lia end
  | match goal with |- context [bv_swrap 32 ?v] => rewrite (Z_dkit.bv_swrap32_id v) by lia end
  | match goal with |- context [bv_unsigned (wz ?v)] => rewrite (unsigned_lit v) by lia end ].

Ltac weq := first [reflexivity | (gnorm; reflexivity) | (f_equal; lia) | (gnorm; f_equal; lia) | (repeat match goal with x := _ |- _ => subst x end; gnorm; f_equal; lia)
  | (match goal with |- ?G => idtac "DBGEQ" G end; fail 1)].

Ltac zfact H := first [lia | (rewrite ?unsigned_lit in H by lia; lia) | (znorm H; lia)].

Ltac zkill H :=
  exfalso; first [ zfact H
    | (repeat match type of H with context [?a <? ?b] =>
               first [replace (a <? b) with true in H by (symmetry; apply Z.ltb_lt; lia) | replace (a <? b) with false in H by (symmetry; apply Z.ltb_nlt; lia)] end;
       repeat match type of H with context [?a =? ?b] =>
               first [replace (a =? b) with true in H by (symmetry; apply Z.eqb_eq; lia) | replace (a =? b) with false in H by (symmetry; apply Z.eqb_neq; lia)] end;
       rewrite ?unsigned_lit in H by lia;
       lazymatch type of H with context [dl_NI] => fail | context [dl_Aw] => fail | context [ds_w_size] => fail | context [cs_next_in] => fail | context [ds_strstart] => fail | _ => idtac end;
       revert H; vm_compute; intro H; first [discriminate H | exact H | (inversion H; fail)])
    | (let T := type of H in idtac "DBGKILL" H T; fail 1)].

Section USED.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.

Definition app_st (inp : list Z) (W : deflate_state) (used : Z) : deflate_state :=
  set_block_start (set_insert (set_strstart
    (set_window W (arr_upd (ds_window W) (ds_strstart W) (arr_slice (arr_of_list inp) (cs_next_in (ds_strm W) - used) used)))
    (ds_strstart W + used)) (ins_add (ds_insert W) used (ds_w_size W))) (ds_strstart W + used).

Lemma sto_append : forall (Q : machine_state -> Prop) (lz : Z) (W : deflate_state) (used : Z)
    (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 a9 a11 a18 : word) (m' : mem),
  STOINV L flush rest0 lo r me W m' -> a9 = wz used -> a11 = wz (ds_strstart W) -> a18 = wz used ->
  cs_input (ds_strm W) = arr_of_list inp -> ds_w_size W = 32768 ->
  0 < used < 32768 -> 0 <= ds_strstart W -> ds_strstart W + used <= 65536 -> 0 <= ds_insert W <= 32768 ->
  used <= cs_next_in (ds_strm W) -> cs_next_in (ds_strm W) <= zlength inp ->
  TK L flush ai0 lz rest0 lo r F fc me Q Z_STO_LASTT (app_st inp W used) ->
  evt usegs Q (MS (stoR L flush ai0 lz r y1 y5 y6 y7 a9 y10 a11 y12 y13 y14 y15 y16 y17 a18 y20 y28 y29 y30 y31)
                  F (wz Z_STO_APPEND) fc None m' (seg_rom usegs)).
Proof using CTX.
  intros until m'. intros INV E9 E11 E18 INPW WSW RU RSTR RSU RINS RUNI RNIL K. subst a9 a11 a18.
  pose proof INV as (DR & DOUT & RM & FRC & STK & MU & WM & MI). unfold sto_frame in FRC. unfold Z_STO_APPEND, stoR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
  pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_open BEL'. pose proof (tc_io _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_open IO'.
  destruct (lo_S L LAY) as (_ & LSm & _). assert (AL : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  pose proof (sto_din _ _ _ _ _ _ CTX m' MU) as DIN.
  open_DST ST. open_A GA. open_D GD. open_zs ZS. open_win Gwin. unfold sto_W, slow_W in MU.
  pose proof (munch_refl [(dl_Aw L, dl_Aw L + 65536); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf.
  pose proof (wmono_refl usegs m') as WMf.
  zstep. zstep. zstep. rewrite ?(Z.mod_small (ds_strstart W)) by lia. zstep. zstep. br_cases Ta1.
  { zkill Ta1. }
  zstep. zstep. zstep. zstep. br_cases Ta2.
  { zkill Ta2. }
  zstep. zstep. br_cases Ta3.
  { zkill Ta3. }
  zstep. zstep. br_cases Ta4.
  { exfalso; exact (Ta4 AL). }
  zstep. zstep. br_cases Ta5.
  { zkill Ta5. }
  zstep. zstep.
  pose proof (din_bytes m' L inp (cs_next_in (ds_strm W) - used) used DIN ltac:(lia) ltac:(lia) ltac:(lia)) as SRC.
  remember (arr_slice (arr_of_list inp) (cs_next_in (ds_strm W) - used) used) as l eqn:El.
  assert (Ll : length (zb8 l) = Z.to_nat used) by (rewrite zb8_length, El; apply arr_slice_length').
  destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat (ds_strstart W)) (Z.to_nat used) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
  rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
  assert (LO1 : length (firstn (Z.to_nat (ds_strstart W)) (av8 (ds_window W) 65536)) = Z.to_nat (ds_strstart W)) by (rewrite length_firstn, av8_length; lia).
  assert (LO3 : length (skipn (Z.to_nat (ds_strstart W) + Z.to_nat used) (av8 (ds_window W) 65536)) = (Z.to_nat 65536 - (Z.to_nat (ds_strstart W) + Z.to_nat used))%nat)
    by (rewrite length_skipn, av8_length; lia).
  replace (dl_NI L + cs_next_in (ds_strm W) - used) with (dl_NI L + (cs_next_in (ds_strm W) - used)) by lia.
  zstep.
  match goal with |- evt _ _ (MS _ _ ?P _ _ _ _) => idtac "DBGAPC" P end.
  call (memcpy_Z (dl_Aw L + ds_strstart W) (dl_NI L + (cs_next_in (ds_strm W) - used)) used).
  1:{ exact SRC. } 1:{ exact Ll. } 1:{ exact O2. } 1:{ first [lia | zsep]. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  pose proof (u8arr_join3z _ (dl_Aw L) _ _ _ (ds_strstart W) used ltac:(lia) ltac:(lia) LO1 O1 PC O3) as WIN.
  unfold zb8 in WIN. rewrite El in WIN. rewrite (av8_blit' (ds_window W) (arr_of_list inp) 65536 (ds_strstart W) (cs_next_in (ds_strm W) - used) used) in WIN by (pose proof (ln_win _ LENS); lia).
  rewrite arr_blit_upd, <- El in WIN.
  pose proof (arr_len_blit (ds_window W) (ds_strstart W) (arr_of_list inp) (cs_next_in (ds_strm W) - used) used) as LNW.
  rewrite arr_blit_upd, <- El, (ln_win _ LENS) in LNW.
  pose proof (av8_zlength (arr_upd (ds_window W) (ds_strstart W) l) 65536 ltac:(lia)) as LWF.
  clear O1 O3 PC POST SRC LO1 LO3.
  pose proof (ins_add_eq (ds_insert W) used (ds_w_size W) ltac:(lia) ltac:(lia) ltac:(lia)) as [EIA RIA].
  zs. zs. zs. zs. zs. zs.
  zstep. br_cases Kmn.
  1: (assert (MN : used < ds_w_size W - ds_insert W) by (first [zfact Kmn | (let T := type of Kmn in idtac "DBGKmn" T; fail 1)])).
  2: (assert (MN : ds_w_size W - ds_insert W <= used) by (first [zfact Kmn | (let T := type of Kmn in idtac "DBGKmnn" T; fail 1)])).
  2: zs.
  all: zs. all: zs. all: zs. all: zs. all: zs.
  all: rewrite ?(Z.mod_small (ds_strstart W + used)) by lia.
  all: zs.
  all: name_mem mB.
  all: tr_groups MUf WMf.
  all: unfold TK in K; eapply K.
  all: unfold app_st; rewrite EIA.
  1: rewrite (proj2 (Z.ltb_lt used (ds_w_size W - ds_insert W))) by lia; replace (ds_insert W + used) with (used + ds_insert W) by lia.
  2: rewrite (proj2 (Z.ltb_ge used (ds_w_size W - ds_insert W))) by lia.
  2: match goal with |- ?G => idtac "DBGNT" G end.
  1: (split; [split; [first [exact ZS | (eexists _, _, _, _; exact ZS)]|]|]);
  [ constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD
                 | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | unfold dwin; dsred; rewrite <- El; exact WIN| exact Gprev| exact Ghead| exact Gpend| | exact LAY];
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
    constructor; dsred; rewrite <- ?El; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact LNW| exact l11| exact l12| exact l13]
  | split; [eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]|];
    split; [exact RM|]; split; [first [exact FRC | (eapply rw_cells_transport; [exact FRC|exact MUf|exact WMf|cbn [disjoint_from]; slia])]|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ].
  1: (split; [split; [first [exact ZS | (eexists _, _, _, _; exact ZS)]|]|]);
  [ constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD
                 | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | unfold dwin; dsred; rewrite <- El; exact WIN| exact Gprev| exact Ghead| exact Gpend| | exact LAY];
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
    constructor; dsred; rewrite <- ?El; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact LNW| exact l11| exact l12| exact l13]
  | split; [eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]|];
    split; [exact RM|]; split; [first [exact FRC | (eapply rw_cells_transport; [exact FRC|exact MUf|exact WMf|cbn [disjoint_from]; slia])]|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ].
Qed.

Variables (Q : machine_state -> Prop) (lz : Z) (XL : deflate_state).
Let used := ai0 - cs_avail_in (ds_strm XL).
Hypothesis HVL : so_inv XL.
Hypothesis WS : ds_w_size XL = 32768.
Hypothesis INP : cs_input (ds_strm XL) = arr_of_list inp.
Hypothesis RAI0 : 0 <= ai0 < 2^31.
Hypothesis RAIL : 0 <= cs_avail_in (ds_strm XL) <= ai0.
Hypothesis RUNI : used <= cs_next_in (ds_strm XL).
Hypothesis K : TK L flush ai0 lz rest0 lo r F fc me Q Z_STO_LASTT (st_wupd XL used).

Lemma sto_used : TK10 L flush ai0 lz rest0 lo r F fc me Q Z_STO_BREAK (dl_S L) XL.
Proof using K RUNI RAIL RAI0 INP WS HVL used CTX inp.
  unfold TK10. intros until m'. intros INV.
  pose proof INV as (DR & DOUT & RM & FRC & STK & MU & WM & MI). unfold sto_frame in FRC. unfold Z_STO_BREAK, stoR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
  pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_open BEL'. pose proof (tc_io _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_open IO'.
  destruct (lo_S L LAY) as (_ & LSm & _). assert (AL : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  pose proof (vi_str _ HVL) as Vstr. pose proof (vi_bs _ HVL) as Vbs. pose proof (vi_wsz _ HVL) as Vwsz. pose proof (vi_ins _ HVL) as Vins.
  pose proof (vi_mat _ HVL) as Vmat. pose proof (vi_ni _ HVL) as Vni. pose proof (vi_inlen _ HVL) as Vinl.
  rewrite WS in Vstr, Vwsz, Vins. rewrite INP, arr_len_of_list in Vinl.
  open_DST ST. open_A GA. open_D GD. open_zs ZS. unfold sto_W, slow_W in MU.
  pose proof (munch_refl [(dl_Aw L, dl_Aw L + 65536); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf.
  pose proof (wmono_refl usegs m') as WMf.
  zstep. br_cases Ka.
  { exfalso; first [lia | (rewrite ?unsigned_lit in Ka by lia; lia) | (let T := type of Ka in idtac "DBGKa" T; fail 1)]. }
  zstep. zstep. br_cases Kb.
  { exfalso; exact (Kb AL). }
  zstep. zstep. br_cases K0.
  { assert (EU : used = 0) by first [ (subst used; lia) | (rewrite ?(Z_dkit.sx32_wz (cs_avail_in (ds_strm XL))) in K0 by lia; rewrite ?unsigned_lit in K0 by lia; subst used; lia) | (let T := type of K0 in idtac "DBGK0" T; fail 1)].
    rewrite EU, st_wupd_0 in K. unfold TK, stoR in K. eapply K. exact INV. }
  assert (NU : used <> 0) by first [ (subst used; lia) | (rewrite ?(Z_dkit.sx32_wz (cs_avail_in (ds_strm XL))) in K0 by lia; rewrite ?unsigned_lit in K0 by lia; subst used; lia) | (let T := type of K0 in idtac "DBGK0n" T; fail 1)].
  zstep. zstep. zstep. zstep. br_cases K1.
  { assert (U1 : 32768 <= used) by first [ (subst used; zfact K1) | (let T := type of K1 in idtac "DBGK1" T; fail 1)].
    rewrite (st_wupd_sup XL used NU ltac:(lia)) in K. cbv zeta in K. rewrite ?strm_sm, ?win_sm, INP in K.
    pose proof (sto_din _ _ _ _ _ _ CTX m' MU) as DIN.
    open_win Gwin.
    zs. zs. zs. zstep. br_cases Kt1.
    { zkill Kt1. }
    zstep. zstep. zstep. zstep. zstep. br_cases Kt2.
    { exfalso.
      assert (NE : dl_NI L + cs_next_in (ds_strm XL) <> ds_w_size XL) by lia.
      replace (0 <? dl_NI L + cs_next_in (ds_strm XL)) with true in Kt2 by (symmetry; apply Z.ltb_lt; lia).
      assert (LX : 0 <= Z.lxor (dl_NI L + cs_next_in (ds_strm XL)) (ds_w_size XL)) by (apply Z.lxor_nonneg; split; intros; lia).
      assert (LX2 : Z.lxor (dl_NI L + cs_next_in (ds_strm XL)) (ds_w_size XL) <> 0) by (intro E; first [apply Z.lxor_eq in E | apply Z.lxor_eq_0_iff in E | rewrite Z.lxor_eq_0_iff in E]; lia).
      replace (Z.lxor (dl_NI L + cs_next_in (ds_strm XL)) (ds_w_size XL) <? 1) with false in Kt2 by (symmetry; apply Z.ltb_ge; lia).
      revert Kt2; vm_compute; intro H; discriminate H. }
    clear DIN.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => pose proof (sto_din _ _ _ _ _ _ CTX mc MU) as DIN end.
    pose proof (din_bytes _ L inp (cs_next_in (ds_strm XL) - ds_w_size XL) (ds_w_size XL) DIN ltac:(lia) ltac:(lia) ltac:(lia)) as SRC.
    remember (arr_slice (arr_of_list inp) (cs_next_in (ds_strm XL) - ds_w_size XL) (ds_w_size XL)) as l eqn:El.
    assert (Ll : length (zb8 l) = Z.to_nat (ds_w_size XL)) by (rewrite zb8_length, El; apply arr_slice_length').
    destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat 0) (Z.to_nat (ds_w_size XL)) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3); clear Gwin.
    rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
    replace (dl_Aw L + 0) with (dl_Aw L) in O2 by lia. replace (dl_Aw L + 0 + ds_w_size XL) with (dl_Aw L + ds_w_size XL) in O3 by lia.
    replace (dl_NI L + cs_next_in (ds_strm XL) - ds_w_size XL) with (dl_NI L + (cs_next_in (ds_strm XL) - ds_w_size XL)) by lia.
    zstep. zstep. zstep.
    gnorm.
    try replace (dl_NI L + cs_next_in (ds_strm XL) - ds_w_size XL) with (dl_NI L + (cs_next_in (ds_strm XL) - ds_w_size XL)) by lia.
    match goal with |- evt _ _ (MS ?R _ ?P _ _ _ _) => idtac "DBGFPC" P R end.
    call (memcpy_Z (dl_Aw L) (dl_NI L + (cs_next_in (ds_strm XL) - ds_w_size XL)) (ds_w_size XL)).
    1:{ exact SRC. } 1:{ exact Ll. } 1:{ exact O2. } 1:{ first [lia | zsep]. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    pose proof (u8arr_join2z _ (dl_Aw L) _ _ (ds_w_size XL) ltac:(rewrite Ll; lia) PC O3) as WIN.
    pose proof (av8_blit' (ds_window XL) (arr_of_list inp) 65536 0 (cs_next_in (ds_strm XL) - ds_w_size XL) (ds_w_size XL) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pose proof (ln_win _ LENS); lia)) as EBL.
    cbn [Z.to_nat firstn app Nat.add] in EBL. unfold zb8 in WIN. rewrite El in WIN. rewrite <- Ll, zb8_length, El, arr_slice_length' in WIN.
    match type of EBL with ?a = _ => match type of WIN with u8arr _ _ _ ?b => replace b with a in WIN by reflexivity end end.
    rewrite EBL, arr_blit_upd, <- El in WIN. clear EBL.
    pose proof (arr_len_blit (ds_window XL) 0 (arr_of_list inp) (cs_next_in (ds_strm XL) - ds_w_size XL) (ds_w_size XL)) as LNW.
    rewrite arr_blit_upd, <- El, (ln_win _ LENS) in LNW.
    pose proof (av8_zlength (arr_upd (ds_window XL) 0 l) 65536 ltac:(lia)) as LWF.
    try clear O1. clear O3 PC POST SRC.
    zs. zs. zs. zs. zs. zs. name_mem mB.
    tr_groups MUf WMf.
    unfold TK in K. eapply K.
    (split; [split; [first [exact ZS | (eexists _, _, _, _; exact ZS)]|]|]);
    [ constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | unfold dwin; dsred; first [exact WIN | (rewrite <- El; exact WIN)]| exact Gprev| exact Ghead| exact Gpend| | exact LAY];
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
      constructor; dsred; rewrite <- ?El; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| first [exact LNW | rewrite WS; exact LNW]| exact l11| exact l12| exact l13]
    | split; [eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]|];
      split; [exact RM|]; split; [first [exact FRC | (eapply rw_cells_transport; [exact FRC|exact MUf|exact WMf|cbn [disjoint_from]; slia])]|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ]. }
  { assert (U1 : used < 32768) by first [ (subst used; zfact K1) | (let T := type of K1 in idtac "DBGK1part" T; fail 1)].
    zstep. zstep. zstep. zstep. zstep. zstep. br_cases K2.
    { assert (U2 : used < ds_window_size XL - ds_strstart XL) by first [ (subst used; zfact K2) | (let T := type of K2 in idtac "DBGK2" T; fail 1)].
      rewrite (st_wupd_app XL used NU ltac:(lia) ltac:(lia)) in K. cbv zeta in K. rewrite ?win_set_strstart, ?strm_sw, ?strm_sss, INP in K.
      change (set_block_start (set_insert (set_strstart (set_window XL (arr_upd (ds_window XL) (ds_strstart XL) (arr_slice (arr_of_list inp) (cs_next_in (ds_strm XL) - used) used)))
                (ds_strstart XL + used)) (ins_add (ds_insert XL) used (ds_w_size XL))) (ds_strstart XL + used)) with (app_st inp XL used) in K.
      match goal with |- ?G => idtac "DBGAPPG" G end.
      eapply (sto_append Q lz XL used); [exact INV| weq| weq| weq| exact INP| exact WS| lia| lia| lia| lia| lia| lia| exact K]. }
    assert (U2 : ds_window_size XL - ds_strstart XL <= used) by first [ (subst used; zfact K2) | (let T := type of K2 in idtac "DBGK2n" T; fail 1)].
    rewrite (st_wupd_sla XL used NU ltac:(lia) ltac:(lia)) in K. cbv zeta in K. rewrite ?win_set_strstart in K.
    match type of K with context [sl_fix ?x] => assert (HX2 : exists X2, X2 = x) by (eexists; reflexivity) end.
    destruct HX2 as [X2 EX2]. rewrite <- EX2 in K.
    pose proof (sl_fix_facts X2) as (E1 & E2 & E3 & E4 & E5 & E6 & E7). pose proof (hw_sl_fix X2) as E8.
    assert (EIN2 : cs_input (ds_strm X2) = arr_of_list inp) by (rewrite EX2, strm_sw, strm_sss; exact INP).
    assert (EWS2 : ds_w_size X2 = ds_w_size XL) by (rewrite EX2; reflexivity).
    assert (ENI2 : cs_next_in (ds_strm X2) = cs_next_in (ds_strm XL)) by (rewrite EX2; reflexivity).
    assert (EM2 : ds_matches X2 = ds_matches XL) by (rewrite EX2; reflexivity).
    assert (ES2 : ds_strstart X2 = ds_strstart XL - ds_w_size XL) by (rewrite EX2; reflexivity).
    assert (EI2 : ds_insert X2 = ds_insert XL) by (rewrite EX2; reflexivity).
    assert (K' : TK L flush ai0 lz rest0 lo r F fc me Q Z_STO_LASTT (app_st inp (sl_fix X2) used)).
    { unfold app_st. rewrite E3, E5, EWS2. rewrite E3, EIN2 in K. exact K. }
    clear K.
    open_win Gwin.
    zstep. zstep. zstep. zs. zstep. br_cases Ts1.
    { zkill Ts1. }
    zstep. br_cases Ts2.
    { zkill Ts2. }
    zstep. br_cases Ts3.
    { zkill Ts3. }
    zstep. zstep. rewrite ?(Z.mod_small (ds_strstart XL - ds_w_size XL)) by lia.
    pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat (ds_w_size XL)) (Z.to_nat (ds_strstart XL - ds_w_size XL)) Gwin ltac:(rewrite av8_length; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
    assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_window XL) (ds_w_size XL) (ds_strstart XL - ds_w_size XL))) = Z.to_nat (ds_strstart XL - ds_w_size XL))
      by (rewrite length_map; apply arr_slice_length').
    destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat 0) (Z.to_nat (ds_strstart XL - ds_w_size XL)) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
    rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
    replace (dl_Aw L + 0) with (dl_Aw L) in O2 by lia. replace (dl_Aw L + 0 + (ds_strstart XL - ds_w_size XL)) with (dl_Aw L + (ds_strstart XL - ds_w_size XL)) in O3 by lia.
    zstep.
    gnorm.
    rewrite ?(Z.mod_small (ds_strstart XL - ds_w_size XL) 18446744073709551616) by lia.
    rewrite ?(Z.mod_small (ds_strstart XL - ds_w_size XL) 4294967296) by lia.
    call (memcpy_Z (dl_Aw L) (dl_Aw L + ds_w_size XL) (ds_strstart XL - ds_w_size XL)).
    1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ lia. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    pose proof (u8arr_join2z _ (dl_Aw L) _ _ (ds_strstart XL - ds_w_size XL) ltac:(rewrite LSRC; lia) PC O3) as WIN.
    pose proof (av8_blit' (ds_window XL) (ds_window XL) 65536 0 (ds_w_size XL) (ds_strstart XL - ds_w_size XL) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pose proof (ln_win _ LENS); lia)) as EBL.
    cbn [Z.to_nat firstn app Nat.add] in EBL. rewrite <- LSRC, length_map, arr_slice_length' in WIN.
    match type of EBL with ?a = _ => match type of WIN with u8arr _ _ _ ?b => replace b with a in WIN by reflexivity end end.
    rewrite EBL, arr_blit_upd in WIN. clear EBL.
    pose proof (arr_len_blit (ds_window XL) 0 (ds_window XL) (ds_w_size XL) (ds_strstart XL - ds_w_size XL)) as LNW.
    rewrite arr_blit_upd, (ln_win _ LENS) in LNW.
    pose proof (av8_zlength (arr_upd (ds_window XL) 0 (arr_slice (ds_window XL) (ds_w_size XL) (ds_strstart XL - ds_w_size XL))) 65536 ltac:(lia)) as LWF.
    try clear O1. clear O3 PC POST SRC LSRC.
    let slide_leaf := fun mv iv => (
      assert (EWd : set_insert (set_matches X2 mv) iv = sl_fix X2)
        by (rewrite (sl_fix_dec X2), EM2, ES2, EI2, ?WS;
            repeat (match goal with |- context [if ?c then _ else _] =>
                      first [replace c with true by (symmetry; apply Z.ltb_lt; first [lia | zfact Ki | zfact Km]) | replace c with false by (symmetry; apply Z.ltb_ge; first [lia | zfact Ki | zfact Km]) | (idtac "DBGIF" c; let T1 := type of Ki in let T2 := type of Km in idtac "DBGKI" T1 "DBGKM" T2; fail 1)]; cbv iota end);
            reflexivity);
      first [replace (wz (ds_strstart XL - ds_w_size XL)) with (wz (ds_strstart (sl_fix X2))) by (rewrite E1, ES2; reflexivity) | idtac];
      match goal with |- ?G => idtac "DBGSLG" G end;
      eapply (sto_append Q lz (sl_fix X2) used);
      [ rewrite <- EWd, EX2;
        (split; [split; [first [exact ZS | (eexists _, _, _, _; exact ZS)]|]|]);
        [ constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; znorm GA; close_cells GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; znorm GD; close_cells GD
                       | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | unfold dwin; dsred; exact WIN| exact Gprev| exact Ghead| exact Gpend| | exact LAY];
          destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
          constructor; dsred; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact LNW| exact l11| exact l12| exact l13]
        | split; [eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]|];
          split; [exact RM|]; split; [first [exact FRC | (eapply rw_cells_transport; [exact FRC|exact MUf|exact WMf|cbn [disjoint_from]; slia])]|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ]
      | weq | weq | weq | rewrite E3; exact EIN2 | rewrite E5, EWS2; exact WS | lia | rewrite E1, ES2; lia | rewrite E1, ES2; lia
      | rewrite E4, ES2, EI2; destruct (Z.ltb_spec (ds_strstart XL - ds_w_size XL) (ds_insert XL)); lia
      | rewrite E3, ENI2; lia | rewrite E3, ENI2; lia | exact K' ]) in
    zs; zstep; zstep; br_cases Km;
    [ | zs; zs ];
    (zs; zs; zstep; br_cases Ki; [ | zs ]); name_mem mB; tr_groups MUf WMf;
    [ slide_leaf (ds_matches XL) (ds_insert XL)
    | slide_leaf (ds_matches XL) (ds_strstart XL - ds_w_size XL)
    | slide_leaf (ds_matches XL + 1) (ds_insert XL)
    | slide_leaf (ds_matches XL + 1) (ds_strstart XL - ds_w_size XL) ]. }
Qed.
End USED.
