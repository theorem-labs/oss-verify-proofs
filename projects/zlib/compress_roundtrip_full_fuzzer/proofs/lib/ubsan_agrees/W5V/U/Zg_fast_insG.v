(** * W5V.U.Zg_fast_insG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(*                   (gfix20,           s4): REGENERATED from the 1.4 base W5V/U/Zg_fast_ins (                   )
   with                                (ported with Zg_fast_dist2 for KDECG's name), then by hand (                 
   insG.sed): ILIF -> ILIFG WS HS (8 conjuncts, ILIF_stepG); KDECG takes the geometry; window 2 * WS, prev WS, head
   HS, w_mask WS - 1 (the porter wrote 4 * LB / 32768 / 32767); the G state (dszG, 17 fields with GEO, lay_openG /
   io_openG, the G munch lemmas of dwinG / dprevG / dheadG). *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_fast_ins.v, source md5                                 , mover md5                                  *)
                                                  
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_slow_frameG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_dist2G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_fast_ins: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).



Section FINS.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Definition KINSFG (Q : machine_state -> Prop) (Y : deflate_state) (hsh : Z) (v10 v11 : word) : Prop :=
  forall (y1 y5 y6 y7 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r fj me Y m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 v10 v11 (wz (ds_strstart Y + 1)) (wz hsh) (wz (dl_Aw L)) (wz (18446744073709551615 - dl_Aw L))
                           (wz (ds_match_length Y - 1)) (wz (ds_ins_h Y)) y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x310)%Z)) fc None m' (seg_rom usegs)).

Definition KIEXG (Q : machine_state -> Prop) (Yf : deflate_state) (v10 v11 : word) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r fj me Yf m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 v10 v11 (wz (ds_strstart Yf + 1)) y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x3c4)%Z)) fc None m' (seg_rom usegs)).







Lemma hash_machrG : forall s ih c hsh hm, ds_hash_shift s = hsh -> ds_hash_mask s = hm -> 0 <= hsh < 32 -> 0 <= hm < 2^31 ->
  Z.land (Z.lxor (bv_swrap 32 (Z.shiftl ih hsh) mod 18446744073709551616) (c mod 18446744073709551616)) hm
  = update_hash s ih c.
Proof.
  intros s ih c hsh hm <- <- H1 H2. rewrite <- (hash_mach s ih c H1 H2).
  rewrite (Z.mod_small (ds_hash_shift s) 32) by lia. reflexivity.
Qed.

Lemma lxor_MxG : forall x, 0 <= x < 18446744073709551616 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x H. pose proof (Z.add_lxor_2land x 18446744073709551615) as E.
  assert (A : Z.land x 18446744073709551615 = x).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite A in E. lia.
Qed.

Lemma fast_noinsG : forall (Q : machine_state -> Prop) (T : deflate_state) (sn se : Z),
  ILIFG WS HS T -> 0 <= ds_match_length T <= 258 -> ds_strstart T + ds_match_length T + 2 <= 2 * WS -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_HEAD (noins_st T)) ->
  (sn = se -> FKAG L WS HS LB flush rest0 lo r fj F fc me Q (noins_st T)) ->
  KDECG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_NOINS T sn se.
Proof using CTX inp.
  intros Q T sn se HI Rml SS2 Rsn Rse KH0 KA0. unfold KDECG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & Rhs2).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_winG Gwin. rewrite SZw in Gwin. pose proof (av8_zlength (ds_window T) (2 * WS) ltac:(lia)) as LWv.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  repeat zs.
  if_cases K1.
  1: { zify_cond K1; rewrite ?unsigned_lit in K1 by lia. exfalso. lia. }
  repeat zs.
  if_cases K2.
  1: { zify_cond K2. assert (H0 : (0 <? dl_Aw L) = true) by (apply Z.ltb_lt; lia).
       assert (H1 : (dl_Aw L + (ds_strstart T + ds_match_length T) mod 4294967296 <? 1) = false) by (apply Z.ltb_ge; lia).
       rewrite H0, H1 in K2. vm_compute in K2. discriminate K2. }
  repeat zs.
  if_cases K3.
  1: { zify_cond K3; rewrite ?unsigned_lit in K3 by lia. exfalso. lia. }
  repeat zs.
  ld8 Gwin (ds_window T) (2 * WS) (dl_Aw L) (ds_strstart T + ds_match_length T) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart T + ds_match_length T) ltac:(lia)) as Rc0.
  remember (arr_get (ds_window T) (ds_strstart T + ds_match_length T)) as c0 eqn:Ec0.
  repeat zs.
  if_cases K4.
  1: { zify_cond K4; rewrite ?unsigned_lit in K4 by lia. exfalso. lia. }
  repeat zs.
  if_cases K5.
  1: { zify_cond K5; rewrite ?unsigned_lit in K5. rewrite lxor_MxG in K5 by lia. exfalso. lia. }
  repeat zs.
  ld8 Gwin (ds_window T) (2 * WS) (dl_Aw L) (ds_strstart T + ds_match_length T + 1) ltac:(apply Rwb; lia).
  repeat zs.
  rewrite (hash_mach T c0 (arr_get (ds_window T) (ds_strstart T + ds_match_length T + 1))) by lia.
  repeat zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (ENO : noins_st T = set_ins_h (set_ins_h (set_match_length (set_strstart T (ds_strstart T + ds_match_length T)) 0) c0)
                                        (update_hash T c0 (arr_get (ds_window T) (ds_strstart T + ds_match_length T + 1))))
    by (rewrite Ec0; reflexivity).
  assert (SI' : FINVG L WS HS LB flush rest0 lo r fj me (noins_st T) mB).
  { rewrite ENO. split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | unfold dwinG; dsred; rewrite SZw; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
      all: f_equal; f_equal; rewrite (Z.mod_small (ds_hash_shift T) 32) by lia; apply (hash_machrG T c0 _ (ds_hash_shift T) (ds_hash_mask T) eq_refl eq_refl); lia.
    - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  if_cases KB.
  - zify_cond KB; rewrite ?unsigned_lit in KB by lia.
    unfold FKG, fastR, Z_FAST_HEAD in KH0. eapply (KH0 KB). exact SI'.
  - zify_cond KB; rewrite ?unsigned_lit in KB by lia.
    zs. specialize (KA0 ltac:(lia)). unfold FKAG, fastR, Z_FAST_FBA in KA0.
    replace (ds_strstart (noins_st T)) with (ds_strstart T + ds_match_length T) in KA0 by reflexivity.
    eapply KA0. exact SI'.
Qed.

Lemma le2_zx16_lG : forall v, 0 <= v < 65536 -> le2 (zx16 (wz v)) = le2 (wz v).
Proof. intros v H. rewrite zx16_small by lia. try reflexivity. Qed.

Lemma fast_inslG : forall (n : nat) (Q : machine_state -> Prop) (Y : deflate_state) (hsh : Z) (v10 v11 : word),
  ILIFG WS HS Y -> ds_hash_shift Y = hsh -> ds_match_length Y = Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 -> ds_strstart Y + Z.of_nat n + 2 < 2 * WS ->
  KIEXG Q (deflate_fast_insert n Y) v10 v11 ->
  KINSFG Q Y hsh v10 v11.
Proof.
  induction n as [|n IH]; intros Q Y hsh v10 v11 HI EHS MLn N1 N258 SSn KEXIT; [lia|].
  unfold KINSFG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct (ILIF_stepG WS HS Y HI) as (HI' & ESS' & EML').
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & Rhs2).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  assert (FIN : forall (a1 a5 a6 a7 a28 a29 a30 a31 : word) (mm : mem),
    FINVG L WS HS LB flush rest0 lo r fj me (insl_st Y) mm ->
    evt usegs Q (MS (fastR L flush r a1 a5 a6 a7 v10 v11 (wz (ds_strstart Y + 1 + 1)) (wz hsh) (wz (dl_Aw L)) (wz (18446744073709551615 - dl_Aw L))
                           (wz (ds_match_length Y - 1 + -1)) (wz (ds_ins_h (insl_st Y))) a28 a29 a30 a31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x3c0)%Z)) fc None mm (seg_rom usegs))).
  { intros until mm. intros SI'. unfold fastR. zstep.
    if_cases KX; zify_cond KX.
    -
      assert (N1' : (1 <= n)%nat) by (rewrite MLn in KX; Z.div_mod_to_equations; lia).
      destruct n as [|n']; [lia|].
      rewrite (fast_insert_more n' Y MLn) in KEXIT.
      replace (wz (ds_strstart Y + 2)) with (wz (ds_strstart (insl_st Y) + 1)) by (rewrite ESS'; f_equal; lia).
      replace (wz (ds_match_length Y - 1 + -1)) with (wz (ds_match_length (insl_st Y) - 1)) by (rewrite EML'; f_equal; lia).
      unfold KINSFG in IH. unfold fastR in IH.
      epose proof (IH Q (insl_st Y) hsh v10 v11 HI' ltac:(rewrite <- EHS; reflexivity) ltac:(rewrite EML', MLn; lia) ltac:(lia) ltac:(lia) ltac:(rewrite ESS'; lia) KEXIT a1 a5 a6 a7 a28 a29 a30 a31 mm SI') as IHX.
      exact IHX.
    -
      assert (N0 : n = 0%nat) by (rewrite MLn in KX; Z.div_mod_to_equations; lia).
      subst n. rewrite (fast_insert_last Y MLn) in KEXIT. unfold KIEXG, fastR in KEXIT.
      replace (wz (ds_strstart Y + 2)) with (wz (ds_strstart (insl_st Y) + 1)) by (rewrite ESS'; f_equal; lia).
      eapply KEXIT. exact SI'. }
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUs.
  zs. zs. zs. zs.
  name_mem mS.
  assert (GwinS : dwinG mS L Y) by (apply (dwinG_munch mA mS L Y _ Gwin MUs WMf); [lia | cbn [disjoint_from]; slia]).
  assert (GprevS : dprevG mS L Y) by (apply (dprevG_munch mA mS L Y _ Gprev MUs WMf); [lia | cbn [disjoint_from]; slia]).
  assert (GheadS : dheadG mS L Y) by (apply (dheadG_munch mA mS L Y _ Ghead MUs WMf); [lia | cbn [disjoint_from]; slia]).
  clear Gwin Gprev Ghead MUs. rename GwinS into Gwin. rename GprevS into Gprev. rename GheadS into Ghead.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mS) as MUg. pose proof (wmono_refl usegs mS) as WMg.
  open_u16G Gprev. open_u16G Ghead. rewrite SZw in Gprev. rewrite SZh in Ghead.
  pose proof (av16_zlength (ds_prev Y) WS ltac:(lia)) as LPv. pose proof (av16_zlength (ds_head Y) HS ltac:(lia)) as LHv.
  pose proof (lng_prev _ LENS) as Lprev. pose proof (lng_head _ LENS) as Lhead.
  pose proof (lgo_h _ _ _ _ LAY) as BHh; unfold blk_ok in BHh.
  assert (AHe : dl_Ah L mod 2 = 0) by (clear - BHh; lia).
  assert (AL : forall x, 0 <= x -> Z.land x 1 = x mod 2).
  { intros x Hx. replace 1 with (Z.ones 1) at 1 by reflexivity. rewrite Z.land_ones by lia. reflexivity. }
  pose proof (lgo_p _ _ _ _ LAY) as BPp; unfold blk_ok in BPp.
  assert (APe : dl_Ap L mod 2 = 0) by (clear - BPp; lia).
  assert (APb : 0 < dl_Ap L) by (clear - BPp; lia).
  pose proof (LmatchModel.land_upper_both (ds_strstart Y + 1) (WS - 1) ltac:(lia) ltac:(lia)) as Rpi.
  zstep. if_cases T1.
  1: { zify_cond T1; rewrite ?unsigned_lit in T1 by lia. exfalso. lia. }
  zs.
  ld8 Gwin (ds_window Y) (2 * ds_w_size Y) (dl_Aw L) (ds_strstart Y + 3) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart Y + 3) ltac:(lia)) as Rc0.
  remember (arr_get (ds_window Y) (ds_strstart Y + 3)) as c0 eqn:Ec0.
  zs. zs. zs. zs. zs.
  rewrite (Z.mod_small hsh 32) by lia.
  pose proof (hash_machrG Y (ds_ins_h Y) c0 hsh (ds_hash_mask Y) EHS eq_refl ltac:(lia) ltac:(lia)) as HM.
  rewrite (Z.mod_small c0 18446744073709551616) in HM by lia. rewrite HM.
  pose proof (update_hash_range Y (ds_ins_h Y) c0 ltac:(lia)) as Rhv.
  remember (update_hash Y (ds_ins_h Y) c0) as h eqn:Eh.
  zs. zs. zs. zs.
  assert (Rhv2 : 0 <= h <= ds_hash_mask Y) by (rewrite Eh; apply update_hash_range; lia).
  rewrite (shl32_shr31 h) by lia.
  zstep. if_cases T2.
  1: { zify_cond T2; rewrite ?unsigned_lit in T2 by lia. exfalso. lia. }
  zs. zs. zs.
  zstep. if_cases T3.
  1: { assert (H0 : (0 <? dl_Ah L) = true) by (apply Z.ltb_lt; lia).
       assert (H1 : (dl_Ah L + 2 * h <? 1) = false) by (apply Z.ltb_ge; lia).
       rewrite H0, H1 in T3. vm_compute in T3. discriminate T3. }
  zstep. if_cases T4.
  1: { zify_cond T4; rewrite ?unsigned_lit in T4 by lia. exfalso. lia. }
  zs.
  zstep. if_cases T5.
  1: { assert (E0 : Z.land (dl_Ah L + 2 * h) 1 = 0) by (rewrite AL by lia; lia).
       rewrite E0 in T5. vm_compute in T5. discriminate T5. }
  zs. zs. zs. zs. zs.
  zstep. if_cases T6.
  1: { rewrite Rwm in T6; rewrite ?Z.shiftl_mul_pow2 in T6 by lia; zify_cond T6; rewrite ?unsigned_lit in T6 by lia. exfalso. lia. }
  zs. zs. zs.
  zstep. if_cases T7.
  1: { rewrite Rwm in T7; rewrite ?Z.shiftl_mul_pow2 in T7 by lia.
       assert (H0 : (0 <? dl_Ap L) = true) by (apply Z.ltb_lt; lia).
       assert (H1 : forall B, 1 <= B -> (B <? 1) = false) by (intros; apply Z.ltb_ge; lia).
       rewrite H0 in T7. rewrite H1 in T7 by lia. vm_compute in T7. discriminate T7. }
  zstep. if_cases T8.
  1: { zify_cond T8; rewrite ?unsigned_lit in T8 by lia. exfalso. lia. }
  zs.
  zstep. if_cases T9.
  1: { rewrite Rwm in T9; rewrite ?Z.shiftl_mul_pow2 in T9 by lia. rewrite AL in T9 by lia. zify_cond T9; rewrite ?unsigned_lit in T9 by lia. exfalso. lia. }
  pose proof (u16arr_read usegs _ (dl_Ah L) (av16 (ds_head Y) HS) h (wz (arr_get (ds_head Y) h)) (wa (dl_Ah L + 2 * h)) Ghead
                (av16_nth (ds_head Y) HS h ltac:(lia)) ltac:(lia) eq_refl) as RD.
  zs. clear RD.
  pose proof (Rhb h ltac:(lia)) as Rhh.
  remember (Z.land (ds_strstart Y + 1) (WS - 1)) as pi eqn:Epi.
  rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
  rewrite Rwm. rewrite <- Epi.
  st16 Gprev (ds_prev Y) WS (dl_Ap L) pi (arr_get (ds_head Y) h) ltac:(apply le2_zx16_lG; lia).
  zstep. if_cases T10.
  1: { zify_cond T10; rewrite ?unsigned_lit in T10 by lia. exfalso. lia. }
  st16 Ghead (ds_head Y) HS (dl_Ah L) h (wrap16 (ds_strstart Y + 1)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
  zs. zs. zs.
  name_mem mB.
  tr_groupsG MUf WMf. tr_groupsG MUg WMg.
  assert (EIH : ds_ins_h (insl_st Y) = h) by (rewrite Eh, Ec0; unfold insl_st, ins_str; dsred; replace (ds_strstart Y + 1 + 2) with (ds_strstart Y + 3) by lia; reflexivity).
  unfold fastR in FIN. rewrite EIH in FIN.
  eapply FIN.
  unfold insl_st.
  subst h pi. replace (ds_strstart Y + 3) with (ds_strstart Y + 1 + 2) in * by lia. rewrite <- Rwm in *. subst c0.
  split; [split|].
  - exact ZS.
  - unfold ins_str. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| (unfold dprevG, u16arr; dsred; rewrite SZw; exact Gprev)| (unfold dheadG, u16arr; dsred; rewrite SZh; exact Ghead)| exact Gpend| close_lens_set LENS | exact LAY1 | exact GEO].
  - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma fast_ins0G : forall (Q : machine_state -> Prop) (T : deflate_state) (sn se : Z),
  ILIFG WS HS T -> 0 <= ds_match_length T <= 258 -> ds_strstart T <= 2 * WS ->
  KINSFG Q (set_match_length T (ds_match_length T - 1)) (ds_hash_shift T) (wz sn) (wz se) ->
  KDECG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_INS T sn se.
Proof using CTX inp.
  intros Q T sn se HI Rml Rss65 HK. unfold KDECG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & Rhs2).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  pose proof (lgo_w _ _ _ _ LAY) as BWw; unfold blk_ok in BWw.
  repeat zs.
  if_cases K1.
  1: { zify_cond K1; rewrite ?unsigned_lit in K1 by lia. exfalso. lia. }
  repeat zs.
  if_cases K2.
  1: { zify_cond K2; rewrite ?unsigned_lit in K2 by lia. exfalso. lia. }
  zs. zs. zs. zs.
  name_mem mB.
  tr_groupsG MUf WMf.
  unfold KINSFG, fastR in HK.
  replace (ds_match_length (set_match_length T (ds_match_length T - 1))) with (ds_match_length T - 1) in HK by reflexivity.
  replace (ds_ins_h (set_match_length T (ds_match_length T - 1))) with (ds_ins_h T) in HK by reflexivity.
  replace (ds_strstart (set_match_length T (ds_match_length T - 1))) with (ds_strstart T) in HK by reflexivity.
  try rewrite Rhm; try rewrite Rwm.
  replace (wz (ds_match_length T + -2)) with (wz (ds_match_length T - 1 - 1)) by (f_equal; lia).
  rewrite lxor_MxG by lia.
  eapply HK.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
  - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma fast_iexitG : forall (Q : machine_state -> Prop) (Yf : deflate_state) (sn se : Z),
  0 <= ds_strstart Yf <= 2 * WS -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_HEAD (set_strstart Yf (ds_strstart Yf + 1))) ->
  (sn = se -> FKAG L WS HS LB flush rest0 lo r fj F fc me Q (set_strstart Yf (ds_strstart Yf + 1))) ->
  KIEXG Q Yf (wz sn) (wz se).
Proof using CTX inp.
  intros Q Yf sn se Rss Rsn Rse KH0 KA0. unfold KIEXG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : FINVG L WS HS LB flush rest0 lo r fj me (set_strstart Yf (ds_strstart Yf + 1)) mB).
  { split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
    - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold FKG, fastR, Z_FAST_HEAD in KH0. eapply (KH0 KB). exact SI'.
  - zs. specialize (KA0 ltac:(lia)). unfold FKAG, fastR, Z_FAST_FBA in KA0.
    replace (ds_strstart (set_strstart Yf (ds_strstart Yf + 1))) with (ds_strstart Yf + 1) in KA0 by reflexivity.
    eapply KA0. exact SI'.
Qed.

Lemma fast_insbrG : forall (Q : machine_state -> Prop) (T : deflate_state) (sn se : Z),
  ILIFG WS HS T -> 3 <= ds_match_length T <= 258 -> ds_strstart T + ds_match_length T + 2 <= 2 * WS -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_HEAD (st_ins T)) ->
  (sn = se -> FKAG L WS HS LB flush rest0 lo r fj F fc me Q (st_ins T)) ->
  KDECG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_INS T sn se.
Proof using CTX inp.
  intros Q T sn se TI Rml SS2 Rsn Rse KH0 KA0.
  pose proof TI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & Rhs2).
  apply (fast_ins0G Q T); [exact TI| lia| lia|].
  set (Y0 := set_match_length T (ds_match_length T - 1)).
  assert (YI : ILIFG WS HS Y0).
  { unfold ILIFG, Y0. dsred. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rwb| split; [exact Rhb| exact Rhs2]]. }
  assert (YML : ds_match_length Y0 = Z.of_nat (Z.to_nat (ds_match_length T - 1))) by (unfold Y0; dsred; rewrite Z2Nat.id; lia).
  assert (N1 : (1 <= Z.to_nat (ds_match_length T - 1))%nat) by lia.
  apply (fast_inslG (Z.to_nat (ds_match_length T - 1)) Q Y0 (ds_hash_shift T) _ _ YI eq_refl YML N1);
    [rewrite Z2Nat.id by lia; lia| rewrite Z2Nat.id by lia; unfold Y0; dsred; lia|].
  destruct (fast_insert_strstart _ Y0 YML N1) as [EYS _]. rewrite Z2Nat.id in EYS by lia.
  rewrite st_ins_eq in KH0, KA0. cbv zeta in KH0, KA0. fold Y0 in KH0, KA0.
  apply (fast_iexitG Q); [rewrite EYS; unfold Y0; dsred; lia| lia| lia| |].
  - intros NE. apply KH0. exact NE.
  - intros EQ. apply KA0. exact EQ.
Qed.
End FINS.
