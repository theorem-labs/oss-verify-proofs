(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_defl_finG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)

(* gp-strip (                  ): live W5V/U/Zg_defl_fin.v md5                                 , record proofs -> DEV STUB (record-base) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit
  ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_putmsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_putmsbG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


Lemma le2_firstn_g : forall v, le2 v = firstn 2 (le8 v).
Proof. intro v. unfold le2, le8, word_to_le_bytes. first [reflexivity | (cbn; reflexivity) | (simpl; reflexivity)]. Qed.

Lemma le8_len_g : forall v, length (le8 v) = 8%nat.
Proof. intro v. unfold le8, word_to_le_bytes. first [reflexivity | (cbn; reflexivity) | (simpl; reflexivity)]. Qed.

Lemma rw_cells_c8_pp : forall m A pre post v,
  rw_cells RtImageU.rtu_psegs m A (pre ++ C8 v :: post) -> rw_cells RtImageU.rtu_psegs m A (pre ++ C2 v :: CB 6 (skipn 2 (le8 v)) :: post).
Proof.
  intros m A pre post v [[Wf B] Z].
  assert (EB : cells_bytes (pre ++ C2 v :: CB 6 (skipn 2 (le8 v)) :: post) = cells_bytes (pre ++ C8 v :: post)).
  { rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite le2_firstn_g. pose proof (firstn_skipn 2 (le8 v)) as FS. f_equal. }
  split; [split|].
  - apply cells_wf_app in Wf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. repeat split; try exact I. all: first [exact W2 | exact (proj2 W2) | (rewrite length_skipn, le8_len_g; reflexivity)].
  - rewrite EB. exact B.
  - rewrite cells_size_app in Z |- *. cbn [cells_size csize] in Z |- *. replace (2 + (6 + cells_size post))%nat with (8 + cells_size post)%nat by lia. exact Z.
Qed.

Lemma rw_cells_c8_at : forall m A cs i v, rw_cells RtImageU.rtu_psegs m A cs -> nth_error cs i = Some (C8 v) ->
  rw_cells RtImageU.rtu_psegs m A (firstn i cs ++ C2 v :: CB 6 (skipn 2 (le8 v)) :: skipn (S i) cs).
Proof.
  intros m A cs i v R H. destruct (nth_error_split cs i (C8 v) H) as (l1 & l2 & -> & Hl).
  assert (E : skipn (S i) (l1 ++ C8 v :: l2) = l2).
  { replace (l1 ++ C8 v :: l2) with ((l1 ++ [C8 v]) ++ l2) by (rewrite <- app_assoc; reflexivity).
    replace (S i) with (length (l1 ++ [C8 v])) by (rewrite length_app; cbn; lia). apply skipn_app_exact. }
  assert (E2 : firstn i (l1 ++ C8 v :: l2) = l1) by (rewrite <- Hl; apply firstn_app_exact).
  rewrite E, E2. apply rw_cells_c8_pp. exact R.
Qed.

Section FING.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma defl_fingG : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> - 2 <= ds_wrap X <= 2 -> ds_wrap X <> 2 ->
  (flush = 4 -> 0 < ds_wrap X ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKEG L WS HS LB rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  DKSG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X. (* mmap-port 1.4: 1.3.1         *)
Proof using All.
  intros Q X HFL RW W2 TRL KOK KEND KT1 KT0. unfold DKG. intros until m'. intros DI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  unfold deflR.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  -
    assert (F4 : flush = 4) by lia. specialize (KEND F4). specialize (KT1 F4). specialize (KT0 F4). specialize (TRL F4). clear KOK.
    pose proof DI as DI0. destruct DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
    destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO]. open_zs ZS. open_A GA.
    lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
    assert (HW : ds_wrap X = -2 \/ ds_wrap X = -1 \/ ds_wrap X = 0 \/ ds_wrap X = 1) by lia.
    zs.
    destruct HW as [EW|[EW|[EW|EW]]]; rewrite EW; zstep; closed_br.
    1,2,3: zs; zs; eapply (KEND ltac:(lia)); exact DI0.
    assert (WP : 0 < ds_wrap X) by lia. specialize (KT1 WP). specialize (KT0 WP). destruct (TRL WP) as (RP0 & RP4 & RAD & LBS & RAO & FPOK & EWR & RPF & ROOMF).
    clear KEND TRL.
    zs. zs. zstep. closed_br.
    clear GA ZS.
    pose proof (lgo_s _ _ _ _ LAY) as LS. destruct LS as (_ & AS16 & _).
    repeat ((let symaddr_p1 := constr:(symaddr Symbols.Ubsan.s_putShortMSB) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail | _ => first [gdecide_false | zs] end)).
    unfold defl_WG in MU. unfold defl_frame in FR.
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] m') as MUk. pose proof (wmono_refl RtImageU.rtu_psegs m') as WMk.
    assert (DJ : disjoint_from [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] (dl_NO L) (Z.of_nat (length rest0))) by (cbn [disjoint_from]; slia).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    call (putShortMSB_specG L WS HS LB X (wrap32 (Z.shiftr (cs_adler (ds_strm X)) 16)) (bv_swrap 32 (Z.shiftr (cs_adler (ds_strm X)) 16 + 0)) lo).
    1:{ destruct DI0 as (Y1 & _). exact Y1. } 1:{ destruct DI0 as (_ & Y2 & _). exact Y2. } 1:{ destruct DI0 as (_ & _ & _ & _ & _ & _ & _ & _ & Y9). exact Y9. } 1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ rewrite ESP. lia. }
    1:{ exact RP0. } 1:{ lia. } 1:{ generalize (Z.shiftr (cs_adler (ds_strm X)) 16) as v; intro v. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_pos_bound; lia. }
    1:{ generalize (Z.shiftr (cs_adler (ds_strm X)) 16) as v; intro v. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. unfold bv_swrap, bv_wrap. cbn [Z.of_N]. change (bv_modulus 32) with 4294967296. change (bv_half_modulus 32) with 2147483648. change (2^32) with 4294967296. Z.div_mod_to_equations. lia. } 1:{ reflexivity. } 1:{ reflexivity. }
    rename PC into PC1, POST into POST1, MI0 into MI1.
    assert (PEND1 : ds_pending (putShortMSB X (wrap32 (cs_adler (ds_strm X) ≫ 16))) = ds_pending X + 2).
    { first [reflexivity | (unfold putShortMSB, put_byte; dsred; reflexivity) | (unfold putShortMSB, put_byte; dsred; lia) | (cbn; lia)]. }
    pose proof PC1 as PC1c. pose proof POST1 as POST1c. pose proof MI1 as MI1c.
    destruct PC1 as [ZS1 ST1]. destruct ST1 as [GA1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_zs ZS1. open_A GA1.
    eapply (rw_cells_c8_at _ _ _ 15) in ZS1; [ | reflexivity ]. cbn [firstn skipn app] in ZS1.
    repeat ((let symaddr_p2 := constr:(symaddr Symbols.Ubsan.s_putShortMSB) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) => fail | _ => first [gdecide_false | zs] end)).
    call (putShortMSB_specG L WS HS LB _ (Z.land (cs_adler (ds_strm X)) 65535) (Z.land (cs_adler (ds_strm X)) 65535) lo).
    1:{ exact PC1c. } 1:{ exact POST1c. } 1:{ exact MI1c. } 1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ rewrite ESP. lia. }
    1:{ rewrite PEND1. lia. } 1:{ rewrite PEND1. lia. }
    1:{ generalize (cs_adler (ds_strm X)) as v; intro v. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound v (2^16) ltac:(lia)) as B16. assert (B32 : 2^16 < 2^32) by (cbv; reflexivity). lia. }
    1:{ generalize (cs_adler (ds_strm X)) as v; intro v. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound v (2^16) ltac:(lia)) as B16. assert (B32 : 2^16 < 2^32) by (cbv; reflexivity). apply Z.mod_small. lia. }
    1:{ reflexivity. }
    1:{ assert (EA : cs_adler (ds_strm (putShortMSB X (wrap32 (cs_adler (ds_strm X) ≫ 16)))) = cs_adler (ds_strm X))
          by (first [reflexivity | (unfold putShortMSB, put_byte; dsred; reflexivity) | (cbn; reflexivity)]).
        rewrite EA. unfold zx16. f_equal. generalize (cs_adler (ds_strm X)) as v; intro v.
        change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap. cbn [Z.of_N].
        change (bv_modulus 64) with 18446744073709551616. change (2^16) with 65536. Z.div_mod_to_equations. lia. }
    rename PC into PC2, POST into POST2.
    lazymatch goal with Hd : DREPG ?mm L (putShortMSB (putShortMSB _ _) _) |- _ => lazymatch goal with Hm : mem_inv _ mm |- _ => rename Hm into MI2 end end.
    pose proof PC2 as PC2c. pose proof POST2 as POST2c. pose proof MI2 as MI2c.
    destruct PC2 as [ZS2 ST2]. destruct ST2 as [GA2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_zs ZS2. open_A GA2.
    repeat ((let symaddr_p3 := constr:(symaddr Symbols.Ubsan.s_flush_pending) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p3) _ _ _ _) => fail | _ => first [gdecide_false | zs] end)).
    assert (DOUT2 : dout x30 L rest0 (ds_strm X)) by exact (dout_munch _ m' x30 L rest0 _ DOUT ROOM MUk WMk DJ).
    clear MUk WMk.
    (* mmap-port 1.4 (as the 1.4 base W5V/U/Zg_defl_fin): deflate()'s stack fact ends at sp - 56; the call takes the
       part below sp - 64 and the slot [sp - 64, sp - 56) rides across it *)
    pose proof (proj2 (stk_split RtImageU.rtu_psegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB.
    call (flush_pending_specG HTFB L WS HS LB _ rest0 (zlength inp) lo).
    1:{ exact PC2c. } 1:{ exact POST2c. } 1:{ exact DOUT2. } 1:{ exact MI2c. }
    1:{ rewrite ESP. exact (proj1 (stk_split RtImageU.rtu_psegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ exact IO. }
    1:{ exact FPOK. } 1:{ first [exact RAO | (unfold put_adler, putShortMSB, put_byte; dsred; exact RAO)]. }
    1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
    name_mem mD.
    lazymatch goal with H : stk RtImageU.rtu_psegs mD lo _ |- _ => rename H into STKF end. rewrite ESP in STKF.
    lazymatch goal with H : DREPG mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dszG (flush_pending _) _ _ _ |- _ => rename H into SZF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    change (flush_pending (putShortMSB (putShortMSB X (wrap32 (cs_adler (ds_strm X) ≫ 16))) (Z.land (cs_adler (ds_strm X)) 65535))) with (flush_pending (put_adler X)) in *.
    revert DRF SZF DOF EWR RPF ROOMF KT1 KT0. generalize (flush_pending (put_adler X)). intros s2 DRF SZF DOF EWR RPF ROOMF KT1 KT0.
    destruct DRF as [ZSF STF]. destruct STF as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSF LAYF GEOF]. open_zs ZSF. open_A GA.
    pose proof SZF as (SZFw & SZFh & SZFl). pose proof (geoG_ranges _ GEOF) as (RgwF & RghF & RglF).
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mD) as MUf. pose proof (wmono_refl RtImageU.rtu_psegs mD) as WMf.
    repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 102460) (* mmap-port 1.4: Z_DEFL_EPI        ; 1.3.1         *) _ _ _ _) => fail | _ => first [gdecide_false | zs] end).
    name_mem mE.
    tr_groupsG MUf WMf.
    assert (DIE : DINVG L WS HS LB rest0 lo r me (set_wrap s2 (- ds_wrap s2)) mE).
    { split; [split|].
      - do 4 eexists. unfold zs_call_cells, zs_priv_cells. dsred. cbn [app]. exact ZSF.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENSF | exact LAYF| exact GEOF].
      - split; [exact SZF|]. split; [dsred; apply (dout_munch _ mD mE L rest0 _ DOF ROOMF MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKF | exact (stk_merge RtImageU.rtu_psegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB ltac:(lia))]|]. split; [exact MU| split; [exact WM| eassumption]]. }
    destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
    + replace (ds_pending s2 <? 1) with true by (symmetry; apply Z.ltb_lt; lia). change (Z.b2z true) with 1.
      eapply (KT1 P0). exact DIE.
    + replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
      eapply (KT0 PN). exact DIE.
  - zs. zs. eapply (KOK ltac:(lia)). exact DI.
Qed.
End FING.
