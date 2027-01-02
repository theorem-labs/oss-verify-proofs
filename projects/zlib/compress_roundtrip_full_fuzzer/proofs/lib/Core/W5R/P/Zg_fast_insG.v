(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         geometry unit g-Zg_fast_insG: prove each frozen W5R/P/ZGS_fast.v statement below (mmap-port template r2; the old
   script of W5R/P/Zg_fast_ins.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_fast_ins.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt acced98afaa35de0abe357924d4a764b *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_lmatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_fast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.

Lemma hash_machr : forall s ih c hsh hm, ds_hash_shift s = hsh -> ds_hash_mask s = hm -> 0 <= hsh < 32 -> 0 <= hm < 2^31 ->
  Z.land (Z.lxor (bv_swrap 32 (Z.shiftl ih hsh) mod 18446744073709551616) (c mod 18446744073709551616)) hm
  = update_hash s ih c.
Proof.
  intros s ih c hsh hm <- <- H1 H2. rewrite <- (hash_mach s ih c H1 H2).
  rewrite (Z.mod_small (ds_hash_shift s) 32) by lia. reflexivity.
Qed.

Lemma fast_noinsG : fast_noins_stmtG.
Proof.
  unfold fast_noins_stmtG.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX Q T sn se HI Rml SS2 Rsn Rse KH0 KA0.
  unfold KDECG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  destruct SZ as (SZw & SZh & SZl).
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_winG Gwin.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  do 5 zs. zs. zs. do 3 zs. rewrite ?Z.mod_small by lia.
  ld8 Gwin (ds_window T) (2 * ds_w_size T) (dl_Aw L) (ds_strstart T + ds_match_length T) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart T + ds_match_length T) ltac:(lia)) as Rc0.
  remember (arr_get (ds_window T) (ds_strstart T + ds_match_length T)) as c0 eqn:Ec0.
  do 4 zs. rewrite ?Z.mod_small by lia. zs.
  ld8 Gwin (ds_window T) (2 * ds_w_size T) (dl_Aw L) (ds_strstart T + ds_match_length T + 1) ltac:(apply Rwb; lia).
  zs. zs. zs.
  rewrite (hash_mach T c0 (arr_get (ds_window T) (ds_strstart T + ds_match_length T + 1))) by lia.
  zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (ENO : noins_st T = set_ins_h (set_ins_h (set_match_length (set_strstart T (ds_strstart T + ds_match_length T)) 0) c0)
                                        (update_hash T c0 (arr_get (ds_window T) (ds_strstart T + ds_match_length T + 1))))
    by (rewrite Ec0; reflexivity).
  assert (SI' : FINVG L WS HS LB flush rest0 lo r me (noins_st T) mB).
  { rewrite ENO. split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | unfold dwinG; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
    - split; [unfold dszG; dsred; exact (conj SZw (conj SZh SZl))|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold FKG, fastR, Z_FAST_HEAD in KH0. eapply (KH0 KB). exact SI'.
  - zs. specialize (KA0 ltac:(lia)). unfold FKAG, fastR, Z_FAST_FBA in KA0.
    replace (ds_strstart (noins_st T)) with (ds_strstart T + ds_match_length T) in KA0 by reflexivity.
    eapply KA0. exact SI'.
Qed.

Definition KINSFG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (Y : deflate_state) (hsh : Z) (v10 v11 : word) : Prop :=
  forall (y1 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me Y m' ->
    evt psegs Q (MS (fastR L r y1 (wz (dl_Ah L)) (wz (ds_match_length Y - 1)) (wz (ds_ins_h Y)) v10 v11 (wz (ds_strstart Y + 1))
                           (wz (HS - 1)) (wz hsh) (wz (WS - 1)) (wz (dl_Aw L)) (wz (dl_Ap L)) y18 y19 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate_fast + 0x250)%Z)) fc None m' (seg_rom psegs)).

Definition KIEXG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (Yf : deflate_state) (v10 v11 : word) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me Yf m' ->
    evt psegs Q (MS (fastR L r y1 y5 y6 y7 v10 v11 (wz (ds_strstart Yf + 1)) y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate_fast + 0x2ac)%Z)) fc None m' (seg_rom psegs)).

Lemma fast_inslG : forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
    (F : bvmap 5 word) (fc : bv 32) (me : mem), slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (n : nat) (Q : machine_state -> Prop) (Y : deflate_state) (hsh : Z) (v10 v11 : word),
  ILIFG WS HS Y -> ds_hash_shift Y = hsh -> ds_match_length Y = Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 -> ds_strstart Y + Z.of_nat n + 2 < 2 * WS ->
  KIEXG L WS HS LB flush rest0 lo r F fc me Q (deflate_fast_insert n Y) v10 v11 ->
  KINSFG L WS HS LB flush rest0 lo r F fc me Q Y hsh v10 v11.
Proof.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX n.
  induction n as [|n IH]; intros Q Y hsh v10 v11 HI EHS MLn N1 N258 SSn KEXIT; [lia|].
  unfold KINSFG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct (ILIF_stepG WS HS Y HI) as (HI' & ESS' & EML').
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & Rhs2).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  assert (FIN : forall (a1 a18 a19 a28 a29 a30 a31 : word) (mm : mem),
    FINVG L WS HS LB flush rest0 lo r me (insl_st Y) mm ->
    evt psegs Q (MS (fastR L r a1 (wz (dl_Ah L)) (wz (ds_match_length Y - 1 + -1)) (wz (ds_ins_h (insl_st Y))) v10 v11 (wz (ds_strstart Y + 1 + 1))
                           (wz (HS - 1)) (wz hsh) (wz (WS - 1)) (wz (dl_Aw L)) (wz (dl_Ap L)) a18 a19 a28 a29 a30 a31)
                    F (wz (symaddr (Symbols.Plain.s_deflate_fast + 0x2a8)%Z)) fc None mm (seg_rom psegs))).
  { intros until mm. intros SI'. unfold fastR. zstep.
    if_cases KX; zify_cond KX.
    -
      assert (N1' : (1 <= n)%nat) by (rewrite MLn in KX; Z.div_mod_to_equations; lia).
      destruct n as [|n']; [lia|].
      rewrite (fast_insert_more n' Y MLn) in KEXIT.
      replace (wz (ds_strstart Y + 2)) with (wz (ds_strstart (insl_st Y) + 1)) by (rewrite ESS'; f_equal; lia).
      replace (wz (ds_match_length Y - 1 + -1)) with (wz (ds_match_length (insl_st Y) - 1)) by (rewrite EML'; f_equal; lia).
      unfold KINSFG, fastR in IH.
      eapply (IH Q (insl_st Y) hsh v10 v11 HI'); [rewrite <- EHS; reflexivity| rewrite EML', MLn; lia| lia| lia| rewrite ESS'; lia| exact KEXIT| exact SI'].
    -
      assert (N0 : n = 0%nat) by (rewrite MLn in KX; Z.div_mod_to_equations; lia).
      subst n. rewrite (fast_insert_last Y MLn) in KEXIT. unfold KIEXG, fastR in KEXIT.
      replace (wz (ds_strstart Y + 2)) with (wz (ds_strstart (insl_st Y) + 1)) by (rewrite ESS'; f_equal; lia).
      eapply KEXIT. exact SI'. }
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  destruct SZ as (SZw & SZh & SZl).
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUs.
  zs.
  name_mem mS.
  assert (GwinS : dwinG mS L Y) by (apply (dwinG_munch mA mS L Y _ Gwin MUs WMf); cbn [disjoint_from]; slia).
  assert (GprevS : dprevG mS L Y) by (apply (dprevG_munch mA mS L Y _ Gprev MUs WMf); cbn [disjoint_from]; slia).
  assert (GheadS : dheadG mS L Y) by (apply (dheadG_munch mA mS L Y _ Ghead MUs WMf); cbn [disjoint_from]; slia).
  clear Gwin Gprev Ghead MUs. rename GwinS into Gwin. rename GprevS into Gprev. rename GheadS into Ghead.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mS) as MUg. pose proof (wmono_refl psegs mS) as WMg.
  open_u16G Gprev. open_u16G Ghead.
  pose proof (lng_prev _ LENS) as Lprev. pose proof (lng_head _ LENS) as Lhead.
  do 4 zs. rewrite ?Z.mod_small by lia.
  zs.
  ld8 Gwin (ds_window Y) (2 * ds_w_size Y) (dl_Aw L) (ds_strstart Y + 3) ltac:(apply Rwb; lia).
  zs. zs. zs. zs. zs.
  rewrite (hash_machr Y (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 3)) hsh (HS - 1) EHS Rhm) by lia.
  pose proof (update_hash_range Y (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 3)) ltac:(lia)) as Rhv.
  remember (update_hash Y (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 3))) as h eqn:Eh.
  zs. zs. rewrite (shl32_shr31 h) by lia. zs.
  pose proof (u16arr_read psegs _ (dl_Ah L) (av16 (ds_head Y) (ds_hash_size Y)) h (wz (arr_get (ds_head Y) h)) (wa (dl_Ah L + 2 * h)) Ghead
                (av16_nth (ds_head Y) (ds_hash_size Y) h ltac:(lia)) ltac:(lia) eq_refl) as RD.
  zs. clear RD.
  pose proof (Rhb h ltac:(lia)) as Rhh.
  zs. zs. zs.
  rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
  pose proof (LmatchModel.land_upper_both (ds_strstart Y + 1) (WS - 1) ltac:(lia) ltac:(lia)) as Rpi.
  remember (Z.land (ds_strstart Y + 1) (WS - 1)) as pi eqn:Epi.
  st16 Gprev (ds_prev Y) (ds_w_size Y) (dl_Ap L) pi (arr_get (ds_head Y) h) ltac:(apply le2_sx16_wz; exact Rhh).
  st16 Ghead (ds_head Y) (ds_hash_size Y) (dl_Ah L) h (wrap16 (ds_strstart Y + 1)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
  zs. name_mem mB.
  tr_groupsG MUf WMf. tr_groupsG MUg WMg.
  assert (EIH : ds_ins_h (insl_st Y) = h) by (rewrite Eh; unfold insl_st, ins_str; dsred; f_equal; f_equal; lia).
  unfold fastR in FIN. rewrite EIH in FIN.
  eapply FIN.
  unfold insl_st.
  subst h pi. replace (ds_strstart Y + 3) with (ds_strstart Y + 1 + 2) in * by lia. rewrite <- Rwm in *.
  split; [split|].
  - exact ZS.
  - unfold ins_str. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1 | exact GEO].
  - split; [unfold dszG; dsred; exact (conj SZw (conj SZh SZl))|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma fast_iexitG : forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
    (F : bvmap 5 word) (fc : bv 32) (me : mem), slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (Yf : deflate_state) (sn se : Z),
  0 <= ds_strstart Yf <= 2 * WS -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> FKG L WS HS LB flush rest0 lo r F fc me Q Z_FAST_HEAD (set_strstart Yf (ds_strstart Yf + 1))) ->
  (sn = se -> FKAG L WS HS LB flush rest0 lo r F fc me Q (set_strstart Yf (ds_strstart Yf + 1))) ->
  KIEXG L WS HS LB flush rest0 lo r F fc me Q Yf (wz sn) (wz se).
Proof.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX Q Yf sn se Rss Rsn Rse KH0 KA0. unfold KIEXG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  destruct SZ as (SZw & SZh & SZl).
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : FINVG L WS HS LB flush rest0 lo r me (set_strstart Yf (ds_strstart Yf + 1)) mB).
  { split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
    - split; [unfold dszG; dsred; exact (conj SZw (conj SZh SZl))|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold FKG, fastR, Z_FAST_HEAD in KH0. eapply (KH0 KB). exact SI'.
  - zs. specialize (KA0 ltac:(lia)). unfold FKAG, fastR, Z_FAST_FBA in KA0.
    replace (ds_strstart (set_strstart Yf (ds_strstart Yf + 1))) with (ds_strstart Yf + 1) in KA0 by reflexivity.
    eapply KA0. exact SI'.
Qed.

Lemma fast_ins0G : forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
    (F : bvmap 5 word) (fc : bv 32) (me : mem), slow_ctxG L WS HS LB inp rest0 lo r me ->
  forall (Q : machine_state -> Prop) (T : deflate_state) (sn se : Z),
  ILIFG WS HS T -> 0 <= ds_match_length T <= 258 -> ds_strstart T <= 2 * WS ->
  KINSFG L WS HS LB flush rest0 lo r F fc me Q (set_match_length T (ds_match_length T - 1)) (ds_hash_shift T) (wz sn) (wz se) ->
  KDECG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_fast + 0x220)%Z) T sn se.
Proof.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX Q T sn se HI Rml Rss65 HK. unfold KDECG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & Rhs2).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  destruct SZ as (SZw & SZh & SZl).
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  do 9 zs. zs. zs. zs. name_mem mB.
  tr_groupsG MUf WMf.
  unfold KINSFG, fastR in HK.
  replace (ds_match_length (set_match_length T (ds_match_length T - 1))) with (ds_match_length T - 1) in HK by reflexivity.
  replace (ds_ins_h (set_match_length T (ds_match_length T - 1))) with (ds_ins_h T) in HK by reflexivity.
  replace (ds_strstart (set_match_length T (ds_match_length T - 1))) with (ds_strstart T) in HK by reflexivity.
  rewrite Rhm, Rwm.
  replace (wz (ds_match_length T + -2)) with (wz (ds_match_length T - 1 - 1)) by (f_equal; lia).
  eapply HK.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
  - split; [unfold dszG; dsred; exact (conj SZw (conj SZh SZl))|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma fast_insbrG : fast_insbr_stmtG.
Proof.
  unfold fast_insbr_stmtG.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX Q T sn se TI Rml SS2 Rsn Rse KH0 KA0.
  pose proof TI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & Rhs2).
  apply (fast_ins0G L WS HS LB flush inp rest0 lo r F fc me CTX Q T sn se); [exact TI| lia| lia|].
  set (Y0 := set_match_length T (ds_match_length T - 1)).
  assert (YI : ILIFG WS HS Y0).
  { unfold ILIFG, Y0. dsred. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rwb|]. split; [exact Rhb| exact Rhs2]. }
  assert (YML : ds_match_length Y0 = Z.of_nat (Z.to_nat (ds_match_length T - 1))) by (unfold Y0; dsred; rewrite Z2Nat.id; lia).
  assert (N1 : (1 <= Z.to_nat (ds_match_length T - 1))%nat) by lia.
  apply (fast_inslG L WS HS LB flush inp rest0 lo r F fc me CTX (Z.to_nat (ds_match_length T - 1)) Q Y0 (ds_hash_shift T) _ _ YI eq_refl YML N1);
    [rewrite Z2Nat.id by lia; lia| rewrite Z2Nat.id by lia; unfold Y0; dsred; lia|].
  destruct (fast_insert_strstart _ Y0 YML N1) as [EYS _]. rewrite Z2Nat.id in EYS by lia.
  rewrite st_ins_eq in KH0, KA0. cbv zeta in KH0, KA0. fold Y0 in KH0, KA0.
  apply (fast_iexitG L WS HS LB flush inp rest0 lo r F fc me CTX Q); [rewrite EYS; unfold Y0; dsred; lia| lia| lia| |].
  - intros NE. apply KH0. exact NE.
  - intros EQ. apply KA0. exact EQ.
Qed.
