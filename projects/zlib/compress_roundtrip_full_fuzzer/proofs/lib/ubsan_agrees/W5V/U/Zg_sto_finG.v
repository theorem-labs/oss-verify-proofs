(** * W5V.U.Zg_sto_finG — U G copy of                    at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                    md5                                  *)
(* w5u-carry (       ): U/Zg_sto_fin.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_readbuf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_ole.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpendG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_headG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_emitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_read2G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel TrSmallModel DeflateSafe
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_fin: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_EMITF : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x6b4)%Z).
Definition Z_STO_TSBF : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x6fc)%Z).





Ltac join_x18G v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?Lt None (TNode ?A ?o2 (TNode (TNode (TNode TEmpty (Some _) TEmpty) ?o10 ?B) ?o6 ?C))) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode Lt None (TNode A o2 (TNode (TNode (TNode TEmpty (Some v) TEmpty) o10 B) o6 C))) F (wz pcj) fc None m rom))
  end.

(* mmap-port G (          ): the two MIN joins the 1.4 base never needs (at its single geometry one arm of each is dead):
   x11 (a1) = have = MIN (pending_buf_size - hdr, 65535) at        , and x10 (a0) = min_block = MIN (have, w_size) at
          .  The bvmap paths (left = xO, right = xI; x_i at positive i + 1): x11 = left.left.right, x10 = right.right.left,
   in the form of join_x18G above. *)
Ltac join_x11G v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode (TNode ?LLL ?o3 (TNode ?p (Some _) ?q)) ?o1 ?LR) None ?R) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode (TNode (TNode LLL o3 (TNode p (Some v) q)) o1 LR) None R) F (wz pcj) fc None m rom))
  end.
Ltac join_x10G v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?Lt None (TNode ?A ?o2 (TNode (TNode ?a (Some _) ?B) ?o6 ?C))) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode Lt None (TNode A o2 (TNode (TNode a (Some v) B) o6 C))) F (wz pcj) fc None m rom))
  end.

Lemma hdr_srlwG : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 3) = Z.shiftr x 3.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
  rewrite E. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 <= x / 2^3 <= x) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]). apply bv_swrap32_id. lia.
Qed.

Ltac dbgG := match goal with |- ?G => fail 1 "DBG:" G end.

Lemma hdr_mach2G : forall b, 0 <= b <= 16 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 ((bv_unsigned (sx32 (wz b)) + 42) mod 18446744073709551616)) 3) = (b + 42) / 2^3.
Proof.
  intros b Hb. unfold sx32.
  assert (E1 : bv_unsigned (wz b) = b) by (apply unsigned_lit; lia).
  rewrite E1. rewrite (bv_swrap32_id b) by lia.
  assert (E2 : bv_unsigned (wz b) = b) by exact E1. rewrite E2. rewrite Z.mod_small by lia.
  rewrite hdr_srlwG by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma lxor_signG : forall x, 0 <= x < 9223372036854775808 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. symmetry. apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0. change 9223372036854775808 with (2^63) in *. rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 63 n) as [E|E]; [|rewrite andb_false_r; reflexivity].
  subst n. rewrite <- (Z.mod_small x (2^63)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Ltac b2zrG := match goal with |- context [Z.b2z ?c] => destruct c end; cbn; lia.
Ltac b2zcG := repeat match goal with |- context [Z.b2z (?a <? ?b)] => destruct (Z.ltb_spec a b) end; cbn [Z.b2z] in *; try lia.
Ltac ubcG K := rewrite ?lxor_signG in K by lia; rewrite ?unsigned_lit in K by b2zrG; revert K; b2zcG.

Lemma sx32_smallG : forall t, 0 <= t < 2^31 -> sx32 (wz t) = wz t.
Proof.
  intros t H. unfold sx32. assert (E1 : bv_unsigned (wz t) = t) by (apply unsigned_lit; lia).
  rewrite E1. rewrite (bv_swrap32_id t) by lia. reflexivity.
Qed.

Ltac kcG K := rewrite ?sx32_smallG in K by lia; rewrite ?Z.add_0_r in K; rewrite ?bv_swrap32_id in K by lia; rewrite ?unsigned_lit in K by lia.
Ltac bdec1G := match goal with
 | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia) | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
 | |- context [?a <=? ?b] => first [ replace (a <=? b) with true by (symmetry; apply Z.leb_le; lia) | replace (a <=? b) with false by (symmetry; apply Z.leb_gt; lia) ]
 | |- context [?a =? ?b] => first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia) | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ]
 end.
(* mmap-port G: min_block stays [t_mb X] (the base rewrote it to its single geometry's 32768 with EMB) *)
Ltac nfcG EMB := unfold fin_cond; cbv zeta; rewrite wrap32_mod, Z.mod_small by lia; unfold Z_FINISH, Z_NO_FLUSH in *;
  do 12 (try bdec1G); cbn; rewrite ?andb_false_r, ?andb_false_l, ?orb_false_r, ?orb_true_r, ?andb_true_r; first [reflexivity | dbgG].


Section FIN.
Variables (L : dlay) (WS HS LB : Z) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HTSB : tr_stored_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.



Lemma sto_epibuG : forall (lz : Z) (dF : deflate_state) (code : Z),
  TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) Z_STO_EPIBU code dF.
Proof using CTX.
  intros lz dF code. unfold TK10G. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR. unfold Z_STO_EPIBU, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. below_openG BEL. pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  open_DSTG ST. open_D GD. unfold sto_WG, slow_WG in MU.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  zstep. zstep. name_mem mB.
  eapply (sto_epiG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX lz dF code).
  tr_groupsG MUf WMf. unfold STOINVG.
  split; [split; [first [exact ZS| eapply dzs_munch; [exact ZS| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|]|].
  { constructor; [exact GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY | exact GEO]. }
  split; [first [exact SZ | exact SZc | (unfold dszG in *; dsred; repeat split; lia)]|]; split; [first [exact DOUT| eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|].
  split; [exact RM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.


Variables (X : deflate_state).
Let Q := slow_post_genG r F fc L WS HS LB (fst (st_final X flush)) (bs_code (snd (st_final X flush))) inp rest0 lo me.
Let left := ds_strstart X - ds_block_start X.
Hypothesis HV : so_inv X.
Hypothesis WSh : ds_w_size X = WS.
Hypothesis PBS : ds_pending_buf_size X = LB * 4. (* mmap-port: the 1.3.1 G edition's PBSX (W5V Zg_stoG passes PBS5) *)
Hypothesis LBS : ds_lit_bufsize X = LB.
Hypothesis RAI : cs_avail_in (ds_strm X) < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis FOK : so_final_ok X flush.
Hypothesis RMF : Box (length (cs_out_rev (ds_strm (fst (st_final X flush)))) <= length rest0)%nat.



Lemma fin_tsbfG : forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (lastv : Z) (m' : mem),
  STOINVG L WS HS LB flush rest0 lo r me X m' -> fin_cond X flush = true -> lastv = fin_last X flush ->
  evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 (wz lastv) (wz (dl_Aw L)) (wz (ds_block_start X + dl_Aw L)) (wz (ds_block_start X)) y13 y14 y15 y16 y17 (wz (fin_len X)) y20 y28 y29 y30 y31)
                  F (wz Z_STO_TSBF) fc None m' (seg_rom usegs)).
Proof using RMF FOK RAO RAI LBS PBS WSh HV HTFB HTSB HFL CTX.
  intros until m'. intros INV FC HLV. subst lastv.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR. unfold Z_STO_TSBF, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'. pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WSh in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _).
  assert (ELEFT : wrap32 (ds_strstart X - ds_block_start X) = left) by (subst left; rewrite wrap32_mod; apply Z.mod_small; lia).
  unfold Q. rewrite st_final_eq, FC, fst_pr, snd_pr.
  assert (RL0 : 0 <= fin_last X flush <= 1) by (unfold fin_last; destruct (_ && _ && _); lia).
  assert (RLEN0 : 0 <= fin_len X <= left /\ fin_len X <= t_have X) by (unfold fin_len, MIN; rewrite ELEFT; destruct (Z.ltb_spec (t_have X) left); lia).
  unfold so_final_ok in FOK. cbv zeta in FOK. rewrite LBS in FOK. rewrite (Z.mul_comm LB 4) in FOK.
  remember (fin_last X flush) as last eqn:Elast0.
  remember (fin_len X) as len eqn:Elen0.
  pose proof ST as ST0. open_DSTG ST. open_A GA. open_zs ZS. unfold sto_WG, slow_WG in MU.
  zstep. zstep. zstep. zstep. zstep.
  assert (C1 : (ds_block_start X + dl_Aw L <? dl_Aw L) = false) by (apply Z.ltb_ge; lia).
  assert (C2 : (ds_block_start X + 9223372036854775808 <? 9223372036854775808) = false) by (apply Z.ltb_ge; lia).
  br_cases K0.
  1:{ exfalso. rewrite lxor_signG in K0 by lia. rewrite C2, C1 in K0. cbn in K0. change (Z.lxor (Z.lxor 0 0) 1) with 1 in K0. rewrite !unsigned_lit in K0 by lia. discriminate K0. }
  zstep. zstep. zstep. zstep.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) (unbox _ RM)) as OL.
  destruct FOK as (BI0 & RP1 & FPOK); [exact FC|].
  (* mmap-port G: the G stored-block contract takes the geometry and dszG (as the 1.3.1 G edition's call) *)
  call (HTSB L WS HS LB X (Some (ds_block_start X)) len last lo).
  1:{ exact ST0. } 1:{ exact SZ. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. eapply dlay_below_lowerG; [exact BEL| lia]. }
  1:{ exact BI0. } 1:{ exact RP1. } 1:{ intros _ C; discriminate C. } 1:{ cbn [fb_buf_okG]. lia. } 1:{ lia. } 1:{ exact RL0. }
  1:{ reflexivity. } 1:{ unfold tsb_buf_ptr; f_equal; lia. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem m1. rewrite ESP in PC. rename PC into STK1. rename PC0 into PST1. rename POST into PSZ1. clear ST0. try clear GA. try clear GB. try clear GC. try clear GD. try clear Glt. try clear Gdt. try clear Gbt. try clear Gblc. try clear Gheap. try clear Gdep. try clear Gwin. try clear Gprev. try clear Ghead. try clear Gpend. try clear LENS. try clear GEO.
  assert (HX1 : exists X1, X1 = tr_stored_block X (Some (ds_block_start X)) len last) by (eexists; reflexivity). destruct HX1 as [X1 EX1].
  pose proof (sb_keep X (Some (ds_block_start X)) len last) as KK. cbv zeta in KK. rewrite <- EX1 in KK, RP1, FPOK, PST1, PSZ1. destruct KK as (K1s & K1w & K1ws & K1hs & K1lbs & K1bs & K1str).
  open_DSTG PST1. open_A GA. rewrite K1bs in GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m1) as MUf. pose proof (wmono_refl usegs m1) as WMf.
  zstep. zstep. zstep. zstep. zstep.
  br_cases K1c. 1:{ exfalso. ubcG K1c. }
  zstep. zstep. name_mem mB.
  assert (HX2 : exists X2, X2 = set_block_start X1 (ds_block_start X1 + len)) by (eexists; reflexivity). destruct HX2 as [X2 EX2].
  rewrite <- EX2 in FPOK.
  assert (K2s : ds_strm X2 = ds_strm X1) by (rewrite EX2; reflexivity).
  apply (dsB_munch m1 mB L X1 [(dl_As L, dl_As L + 212)]) in GB; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ].
  tr_groupsG MUf WMf.
  assert (ST2 : DSTG mB L X2).
  { rewrite EX2, K1bs.
    constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS
                 | first [exact LAY | eassumption] (* mmap-port G: the post's (X1's) dlay fact, not X's *)
                 | first [exact GEO | eassumption]]. }
  clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
  assert (ES2 : ds_strm X2 = ds_strm X) by (rewrite K2s; exact K1s).
  assert (LB2 : ds_lit_bufsize X2 = LB) by (rewrite EX2; change (ds_lit_bufsize (set_block_start X1 (ds_block_start X1 + len))) with (ds_lit_bufsize X1); rewrite K1lbs; exact LBS).
  assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; exact PSZ1).
  assert (FP2 : fp_ok X2) by (apply fp_ok_of_soG; rewrite LB2, (Z.mul_comm LB 4); exact FPOK).
  assert (EF : st_femit X flush = flush_pending X2) by (unfold st_femit; cbv zeta; rewrite <- Elen0, <- Elast0, <- EX1, <- EX2; reflexivity).
  rewrite st_final_eq, FC, fst_pr in RMF. rewrite EF in RMF |- *.
  zstep.
  call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
  1:{ split; [exists zp1, zp2, zp3, zresv; rewrite ES2; exact ZS | exact ST2]. }
  1:{ exact SZ2. }
  1:{ unfold dout. rewrite ES2. exact DOUT. }
  1:{ match goal with H : mem_inv usegs _ |- _ => exact H end. }
  1:{ rewrite ESP. exact STK1. }
  1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. eapply dlay_below_lowerG; [exact BEL| lia]. }
  1:{ exact IO. }
  1:{ exact FP2. }
  1:{ rewrite ES2. exact RAO. }
  1:{ exact (unbox _ RMF). }
  1:{ reflexivity. }
  Ltac finish_invG ESP RMF :=
    unfold STOINVG;
    repeat match goal with H : DREPG _ _ _ |- _ => destruct H end;
    repeat match goal with H : DSTG _ _ _ |- _ => destruct H end;
    try (match goal with H : stk usegs _ lo (bv_unsigned (wz _)) |- _ => rewrite ESP in H end);
    repeat (first [assumption | exact RMF | split]); try exact RMF; try (rewrite ESP; assumption); try (unfold sto_WG, slow_WG; assumption);
    try lia;
    match goal with |- ?G => fail 0 "REMAIN" G end.
  zstep. br_cases Kl.
  - rewrite ?unsigned_lit in Kl by lia. assert (EL0 : last = 0) by lia. rewrite EL0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
    zstep. zstep.
    eapply (sto_epiG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX 1 (flush_pending X2) (bs_code need_more)).
    finish_invG ESP RMF.
  - rewrite ?unsigned_lit in Kl by lia. assert (EL1 : last = 1) by lia. rewrite EL1. replace (negb (1 =? 0)) with true by reflexivity. cbv iota.
    zstep.
    eapply (sto_epibuG 1 (flush_pending X2) (bs_code finish_started)).
    finish_invG ESP RMF.
Qed.

Lemma fin_a70G : forall (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m' : mem),
  STOINVG L WS HS LB flush rest0 lo r me X m' -> fin_cond X flush = true -> fin_last X flush = 0 ->
  evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 (wz 0) y10 y11 (wz (ds_block_start X)) y13 y14 y15 y16 y17 (wz (fin_len X)) y20 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x6e8)%Z)) fc None m' (seg_rom usegs)).
Proof using RMF FOK RAO RAI LBS PBS WSh HV HTFB HTSB HFL CTX.
  intros until m'. intros INV FC HL. unfold stoRG.
  pose proof INV as INV0.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY. destruct (lgo_S _ _ _ _ LAY) as (SS1 & SS2 & SS3).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WSh in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _).
  open_DSTG ST. open_A GA. open_zs ZS. unfold sto_WG, slow_WG in MU.
  zstep. zstep. zstep. zstep. zstep.
  br_cases K.
  1:{ exfalso. rewrite ?unsigned_lit in K by b2zrG. revert K. b2zcG. }
  eapply (fin_tsbfG _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 m'); [exact INV0 | exact FC | symmetry; exact HL].
Qed.

Lemma fin_b2cG : forall (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m' : mem),
  STOINVG L WS HS LB flush rest0 lo r me X m' -> fin_cond X flush = true ->
  evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 (wz (fin_last X flush)) y10 y11 (wz (ds_block_start X)) y13 y14 y15 y16 y17 (wz (fin_len X)) y20 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x7a4)%Z)) fc None m' (seg_rom usegs)).
Proof using RMF FOK RAO RAI LBS PBS WSh HV HTFB HTSB HFL CTX.
  intros until m'. intros INV FC. unfold stoRG.
  pose proof INV as INV0.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY. destruct (lgo_S _ _ _ _ LAY) as (SS1 & SS2 & SS3).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WSh in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _).
  open_DSTG ST. open_A GA. open_zs ZS. unfold sto_WG, slow_WG in MU.
  zstep. zstep. zstep. zstep. zstep.
  br_cases K.
  2:{ exfalso. rewrite ?unsigned_lit in K by b2zrG. revert K. b2zcG. }
  eapply (fin_tsbfG _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fin_last X flush) m'); [exact INV0 | exact FC | reflexivity].
Qed.

Lemma fin_emitfG : forall (y1 y5 y6 y7 y9 y10 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
  STOINVG L WS HS LB flush rest0 lo r me X m' -> fin_cond X flush = true ->
  evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 y9 y10 (wz (t_have X)) (wz (ds_block_start X)) (wz left) (wz left) y15 y16 y17 y18 y20 y28 y29 y30 y31)
                  F (wz Z_STO_EMITF) fc None m' (seg_rom usegs)).
Proof using RMF FOK RAO RAI LBS PBS WSh HV HTFB HTSB HFL CTX.
  intros until m'. intros INV FC. unfold Z_STO_EMITF, stoRG.
  pose proof INV as INV0.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY. destruct (lgo_S _ _ _ _ LAY) as (SS1 & SS2 & SS3).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WSh in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _).
  assert (ELEFT : wrap32 (ds_strstart X - ds_block_start X) = left) by (subst left; rewrite wrap32_mod; apply Z.mod_small; lia).
  assert (EFL : fin_len X = (if left <? t_have X then left else t_have X)).
  { unfold fin_len, MIN. rewrite ELEFT. destruct (Z.ltb_spec (t_have X) left), (Z.ltb_spec left (t_have X)); lia. }
  open_DSTG ST. open_A GA. open_zs ZS. unfold sto_WG, slow_WG in MU.
  zstep. zstep.
  join_x18G (wz (fin_len X)) (symaddr (Symbols.Ubsan.s_deflate_stored + 0x6c0)%Z).
  { br_cases K1.
    - try rewrite Z.add_0_r in K1. try rewrite (bv_swrap32_id (ds_strstart X - ds_block_start X)) in K1 by lia. try rewrite (sx32_smallG (t_have X)) in K1 by lia. try rewrite ?unsigned_lit in K1 by lia.
      try rewrite (bv_swrap32_id (t_have X)) in K1 by lia. rewrite ?unsigned_lit in K1 by lia.
      replace (wz (fin_len X)) with (wz (t_have X)) by (f_equal; rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia).
      try rewrite (bv_swrap32_id (t_have X)) by lia.
      try rewrite sx32_smallG by lia. apply evt_done. cbv [mkR]. unfold sx32. rewrite ?unsigned_lit by lia.
      rewrite ?Z.add_0_r, ?(bv_swrap32_id (t_have X)) by lia. reflexivity.
    - zstep. try rewrite Z.add_0_r. try rewrite (bv_swrap32_id (ds_strstart X - ds_block_start X)) by lia. apply evt_done. cbv [mkR].
      rewrite ?Z.add_0_r, ?(bv_swrap32_id (t_have X)) in K1 by lia. rewrite ?unsigned_lit in K1 by lia.
      replace (wz (fin_len X)) with (wz left) by (f_equal; rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia).
      reflexivity. }
  intros ms' ->.
  zstep. zstep. zstep.
  br_cases K2.
  - assert (F4 : flush <> 4).
    { intro E. rewrite E in K2. first [ (vm_compute in K2; first [discriminate K2 | (apply K2; reflexivity) | lia]) | (revert K2; dbgG) ]. }
    zstep. eapply fin_a70G; [exact INV0 | exact FC | ].
    unfold fin_last. replace (flush =? Z_FINISH) with false by (symmetry; apply Z.eqb_neq; unfold Z_FINISH; lia). reflexivity.
  - assert (F4 : flush = 4).
    { destruct (Z.eq_dec flush 4) as [E|E]; [exact E|]. exfalso. rewrite ?unsigned_lit in K2 by lia.
      first [ lia | (apply E; exact K2) | (unfold bv_eqb in K2; apply Z.eqb_eq in K2; lia) | (revert K2; dbgG) ]. }
    zstep. zstep. br_cases K3.
    1:{ exfalso. first [lia | (revert K3; dbgG)]. }
    zstep. zstep. br_cases K4.
    1:{ exfalso. first [ (replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K4 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
        rewrite SS2 in K4; unfold bv_eqb in K4; apply K4; reflexivity) | (revert K4; dbgG) ]. }
    zstep. zstep. br_cases K5.
    + rewrite ?bv_swrap32_id in K5 by lia. rewrite ?unsigned_lit in K5 by lia.
      rewrite sx32_smallG, unsigned_lit in K5 by lia.
      assert (A0 : cs_avail_in (ds_strm X) = 0) by exact K5.
      zstep. zstep. zstep. zstep.
      assert (KB2 : forall (y1 y5 y6 y7 s1v y10 y11 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word), s1v = wz (fin_last X flush) ->
        evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 s1v y10 y11 (wz (ds_block_start X)) y13 y14 y15 y16 y17 (wz (fin_len X)) y20 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x7a4)%Z)) fc None m' (seg_rom usegs))).
      { intros until s1v. intros y10' y11' y13' y14' y15' y16' y17' y20' y28' y29' y30' y31' ->. eapply fin_b2cG; [exact INV0 | exact FC]. }
      eapply KB2. f_equal. unfold fin_last. rewrite EFL, ELEFT. subst left.
      rewrite !Z.add_0_r, !bv_swrap32_id by lia. rewrite !Z.mod_small by lia.
      rewrite F4. unfold Z_FINISH. rewrite Z.eqb_refl, A0. cbn [Z.eqb andb].
      destruct (Z.ltb_spec (ds_strstart X - ds_block_start X) (t_have X)), (Z.ltb_spec (t_have X) (ds_strstart X - ds_block_start X)); cbn [Z.b2z Z.lxor];
      repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) end; first [reflexivity | lia].
    + rewrite ?bv_swrap32_id in K5 by lia. rewrite ?unsigned_lit in K5 by lia.
      rewrite sx32_smallG, unsigned_lit in K5 by lia.
      assert (A0 : cs_avail_in (ds_strm X) <> 0) by first [lia | (unfold bv_eqb in K5; apply Z.eqb_neq in K5; lia) | (intro E; apply K5; rewrite E; reflexivity) | (revert K5; dbgG)].
      zstep. eapply fin_a70G; [exact INV0 | exact FC | ].
      unfold fin_last. replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A0).
      destruct (flush =? Z_FINISH); reflexivity.
Qed.

Lemma sto_finalG : KFING L WS HS LB flush ai0 rest0 lo r F fc me Q X.
Proof using RMF FOK RAO RAI LBS PBS WSh HV left HTFB HTSB HFL CTX.
  unfold KFING, TK10G. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR. unfold Z_STO_FINAL, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'. pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WSh in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & H57). rewrite PBS in ETH.
  open_DSTG ST. open_A GA. open_D GD. open_zs ZS. unfold sto_WG, slow_WG in MU.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* mmap-port G: have = MIN (pending_buf_size - hdr, 65535) (bltu a1,a2 at        ; else mv a1,a2). At the base's single
     geometry pending_buf_size - hdr < 65535 always; at G both arms are live, and both leave a1 = have at        . *)
  join_x11G (wz (t_have X)) (symaddr (Symbols.Ubsan.s_deflate_stored + 0x644)%Z).
  { br_cases K1; [| zstep]; rewrite hdr_mach2G in K1 by lia; rewrite ?hdr_mach2G by lia;
      rewrite (Z.mod_small ((ds_bi_valid X + 42) / 2 ^ 3)) in K1 by lia; rewrite ?(Z.mod_small ((ds_bi_valid X + 42) / 2 ^ 3)) by lia;
      rewrite ?PBS in K1; rewrite ?PBS;
      rewrite ?unsigned_lit in K1 by lia; apply evt_done.
    - assert (TH : t_have X = LB * 4 - (ds_bi_valid X + 42) / 2 ^ 3)
        by (rewrite ETH; destruct (Z.ltb_spec (LB * 4 - (ds_bi_valid X + 42) / 2 ^ 3) 65536); lia).
      rewrite TH. reflexivity.
    - assert (TH : t_have X = 65535)
        by (rewrite ETH; destruct (Z.ltb_spec (LB * 4 - (ds_bi_valid X + 42) / 2 ^ 3) 65536); lia).
      rewrite TH. reflexivity. }
  intros ms' ->.
  zstep. zstep. zstep. zstep. zstep.
  br_cases K2; [exfalso; ubcG K2|].
  zstep. zstep. zstep.
  pose proof (t_mb_eq X ltac:(lia)) as EMB. rewrite WSh in EMB.
  assert (RMB : 0 <= t_mb X <= t_have X /\ t_mb X <= WS) by (rewrite EMB; destruct (Z.leb_spec (t_have X) WS); lia).
  (* mmap-port G: min_block = MIN (have, w_size) (bltu a0,a4 at        ; else mv a0,a4). At the base's geometry
     w_size < have always; at G both arms are live, and both leave a0 = min_block at        . *)
  join_x10G (wz (t_mb X)) (symaddr (Symbols.Ubsan.s_deflate_stored + 0x668)%Z).
  { br_cases K3; [| zstep]; rewrite ?Z.add_0_r, ?(bv_swrap32_id (t_have X)), ?(sx32_smallG (ds_w_size X)) in K3 by lia;
      rewrite ?unsigned_lit in K3 by lia; apply evt_done.
    - assert (TM : t_mb X = WS) by (rewrite EMB; destruct (Z.leb_spec (t_have X) WS); lia).
      rewrite TM. rewrite ?(sx32_smallG (ds_w_size X)) by lia. rewrite WSh. reflexivity.
    - assert (TM : t_mb X = t_have X) by (rewrite EMB; destruct (Z.leb_spec (t_have X) WS); lia).
      rewrite TM. first [reflexivity
        | (rewrite ?Z.add_0_r, ?(bv_swrap32_id (t_have X)), ?(sx32_smallG (t_have X)) by lia; reflexivity)
        | (rewrite ?Z.add_0_r, ?(bv_swrap32_id (t_have X)) by lia; rewrite ?(Z.mod_small (t_have X)) by lia; reflexivity)
        | dbgG]. }
  intros ms' ->.
  zstep. zstep.
  assert (KNO : fin_cond X flush = false -> TK10G L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_EPI 0 X).
  { intros NFC. unfold Q. rewrite st_final_eq, NFC, fst_pr, snd_pr. exact (sto_epiG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX 1 X (bs_code need_more)). }
  unfold TK10G in KNO.
  assert (KEM : forall (y1 y5 y6 y7 y9 y10 y15 y16 y17 y18 y20 y28 y29 y30 y31 a3v a4v : word), fin_cond X flush = true -> a3v = wz left -> a4v = wz left ->
     evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 y9 y10 (wz (t_have X)) (wz (ds_block_start X)) a3v a4v y15 y16 y17 y18 y20 y28 y29 y30 y31)
                  F (wz Z_STO_EMITF) fc None m' (seg_rom usegs))).
  { intros until a4v. intros FC -> ->. eapply fin_emitfG; [exact INV | exact FC]. }
  br_cases K4; kcG K4.
  1:{ eapply KEM; [ | reflexivity | f_equal; rewrite ?Z.add_0_r, ?bv_swrap32_id by lia; reflexivity ].
      unfold fin_cond; cbv zeta; rewrite wrap32_mod, Z.mod_small by lia.
      replace (t_mb X <=? ds_strstart X - ds_block_start X) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  zstep. zstep. zstep. br_cases K5; kcG K5.
  1:{ assert (F0 : flush = 0) by first [lia | (revert K5; dbgG)].
      eapply KNO; [ nfcG EMB | exact INV ]. }
  assert (F0 : flush <> 0) by first [lia | (revert K5; dbgG)].
  zstep. zstep. zstep. zstep.
  destruct (lgo_S _ _ _ _ LAY) as (SS1 & SS2 & SS3).
  br_cases K6; kcG K6;
    (rewrite Z.mod_small in K6 by lia;
     (destruct (Z.eq_dec flush Z_FINISH) as [E4|E4]; [rewrite (proj2 (Z.eqb_eq _ _) E4) in K6 | rewrite (proj2 (Z.eqb_neq _ _) E4) in K6]);
     (destruct (Z_lt_le_dec 0 (ds_strstart X - ds_block_start X)) as [EL|EL];
      [rewrite (proj2 (Z.ltb_lt _ _) EL) in K6 | rewrite (proj2 (Z.ltb_ge _ _) EL) in K6]);
     try (exfalso; vm_compute in K6; first [discriminate K6 | (apply K6; reflexivity) | congruence])).
  1:{ eapply KNO; [ nfcG EMB | exact INV ]. }
  all: zstep; zstep; br_cases K7; [exfalso; first [lia | (revert K7; dbgG)] | ];
       zstep; zstep; br_cases K8;
       [ exfalso; first [ (replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K8 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
                           rewrite SS2 in K8; unfold bv_eqb in K8; apply K8; reflexivity) | (revert K8; dbgG) ] | ];
       zstep; zstep; zstep; br_cases K9; kcG K9;
       [ eapply KNO; [ nfcG EMB | exact INV ]
       | zstep; zstep; zstep; br_cases K10; kcG K10;
         [ first [ (exfalso; lia) | eapply KNO; [ nfcG EMB | exact INV ] ]
         | eapply KEM; [ nfcG EMB | reflexivity | f_equal; rewrite ?Z.add_0_r, ?bv_swrap32_id by lia; reflexivity ] ] ].
Qed.
End FIN.
