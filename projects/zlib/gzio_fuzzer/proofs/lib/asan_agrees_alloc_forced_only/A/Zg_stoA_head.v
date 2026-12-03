(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_sto_head.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 226 of its 252 lines of code are new or changed and 154 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_stoA_head.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Zg_sto_head.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_defl_iface Z_slowA_pass Zg_defl_ifaceA Zg_stoA_defs Zg_stoA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Lemma swrap32_cases : forall v, 0 <= v < 2^32 ->
  (v < 2^31 /\ bv_swrap 32 v mod 18446744073709551616 = v) \/ (2^31 <= v /\ bv_swrap 32 v mod 18446744073709551616 = v + 2^64 - 2^32).
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div]. change (4294967296 `div` 2) with 2147483648.
  change (2^31) with 2147483648 in *. change (2^32) with 4294967296 in *. change (2^64) with 18446744073709551616.
  destruct (Z_lt_le_dec v 2147483648); [left|right]; split; try lia; Z.div_mod_to_equations; lia.
Qed.

Lemma lor_lxor_zero : forall a b c d, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  Z.b2z (Z.lor (Z.lxor a b) (Z.lxor c d) <? 1) = (if (a =? b) && (c =? d) then 1 else 0).
Proof.
  intros a b c d Ha Hb Hc Hd.
  assert (N1 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia). assert (N2 : 0 <= Z.lxor c d) by (apply Z.lxor_nonneg; lia).
  assert (N3 : 0 <= Z.lor (Z.lxor a b) (Z.lxor c d)) by (apply Z.lor_nonneg; lia).
  destruct (Z.eq_dec (Z.lor (Z.lxor a b) (Z.lxor c d)) 0) as [Z0|NZ].
  - pose proof Z0 as Z0'. apply Z.lor_eq_0_iff in Z0 as [Z1 Z2]. apply Z.lxor_eq in Z1. apply Z.lxor_eq in Z2. subst.
    rewrite Z0', !Z.eqb_refl. reflexivity.
  - replace (Z.lor (Z.lxor a b) (Z.lxor c d) <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (Z.eqb_spec a b); [| reflexivity]. destruct (Z.eqb_spec c d); [| reflexivity]. subst.
    exfalso. apply NZ. rewrite !Z.lxor_nilpotent. reflexivity.
Qed.

Lemma lastv_mach : forall flush a v, 0 <= flush <= 5 -> 0 <= a <= 65535 -> 0 <= v < 2^32 ->
  Z.b2z (Z.lor (Z.lxor flush 4) (Z.lxor a (bv_swrap 32 v mod 18446744073709551616)) <? 1) = (if (flush =? 4) && (a =? v) then 1 else 0).
Proof.
  intros flush a v Hf Ha Hv.
  destruct (swrap32_cases v Hv) as [[C E]|[C E]]; rewrite E.
  - apply lor_lxor_zero; lia.
  - rewrite lor_lxor_zero by lia. destruct (Z.eqb_spec a (v + 2^64 - 2^32)); destruct (Z.eqb_spec a v); try reflexivity; exfalso; lia.
Qed.

Lemma lx_eq : forall a b, 0 <= a -> 0 <= b -> Z.b2z (Z.lxor a b <? 1) = (if a =? b then 1 else 0).
Proof.
  intros a b Ha Hb. assert (N : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  destruct (Z.eqb_spec a b) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - replace (Z.lxor a b <? 1) with false; [reflexivity|]. symmetry; apply Z.ltb_ge.
    destruct (Z.eq_dec (Z.lxor a b) 0) as [Z0|]; [|lia]. apply Z.lxor_eq in Z0. contradiction.
Qed.

Lemma land_ifs : forall a b : bool, Z.land (if a then 1 else 0) (if b then 1 else 0) = (if a && b then 1 else 0).
Proof. intros [|] [|]; reflexivity. Qed.

Lemma seqz_f4 : forall flush, 0 <= flush <= 5 -> ((flush + -4) mod 18446744073709551616 <? 1) = (flush =? Z_FINISH).
Proof.
  intros flush H. assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.

Lemma brk_val : forall a b c d : bool, Z.land (Z.land (Z.b2z a) (if b then 1 else 0)) (Z.lor (Z.b2z c) (Z.b2z d)) = (if a && b && (c || d) then 1 else 0).
Proof. intros [|] [|] [|] [|]; reflexivity. Qed.
Ltac bcl EB := revert EB; unfold Z_FINISH, Z_NO_FLUSH;
  repeat match goal with |- context[?a =? ?b] => destruct (Z.eqb_spec a b) | |- context[?a <? ?b] => destruct (Z.ltb_spec a b) end;
  cbn; intros; try reflexivity; try discriminate; exfalso; lia.

Section HD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVS L flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma S_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

Variables (mb : mem) (X : deflate_state) (Q : machine_state -> Prop).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis AM : forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m'.
Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.

Definition KBRK : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem)
         (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m' j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
    evt asegs Q (MS (stoRA L flush sp gp tp y1 y5 y6 y7 (wz 1) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31) F (wz STA_BRK) fc None m' (seg_rom asegs)).

Definition KEMT : Prop :=
  forall (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem)
         (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m' j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
    evt asegs Q (MS (mkR (wz STA_TSB1_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz (sb_lastv X flush)) (wz (dl_As L + 96)) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
                         y14 y15 y16 y17 (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
                         (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_TR_STORED_BLOCK_G) fc None m' (seg_rom asegs)).

Hypothesis KB : sb_broke X flush 32768 = true -> KBRK.
Hypothesis KE : sb_broke X flush 32768 = false -> KEMT.

Lemma srliw3h : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 3) = x / 2^3.
Proof.
  intros x H. assert (E : bv_wrap 32 x = x).
  { unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. apply Z.mod_small. lia. }
  rewrite E, Z.shiftr_div_pow2 by lia. apply bv_swrap32_id.
  pose proof (Z.div_pos x (2^3) ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound x (2^3) x ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma head_tail : forall (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 w18 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  WI mb X m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv -> sb_hdr X <= cs_avail_out (ds_strm X) -> w18 = wz (sb_len X) ->
  evt asegs Q
    (MS (stoRA L flush sp gp tp x1 x5 x6 x7 (wz 1) x10 (wz (dl_S L)) x12 x13 x14 x15 x16 x17 w18
               (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) x28 x29 x30 x31) F (wz 0x9257c) fc None m (seg_rom asegs)).
Proof using KE KB have v AM RSTR RBS RAI RAO RBV HFL LV IO BEL LAY SPH LOS LO inp Σ AF RT.
  intros until zresv. intros W HH E18. subst w18. pose proof W as W0. winv_intro W. unfold stoRA in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof S_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DST ST. open_A GA. open_D GD.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  pose proof (P.Zg_sto_head.sb_left_eq' X RBS RSTR) as ELEFT.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  - zstep. zstep. zstep. zstep. sl. zs. zstep. zstep. zstep. zstep. zstep.
    rewrite (bv_swrap32_id (sb_len X - (ds_strstart X - ds_block_start X))) by lia.
    rewrite (Z.mod_small (sb_len X - (ds_strstart X - ds_block_start X)) 18446744073709551616) by lia.
    rewrite (lx_eq (sb_len X - (ds_strstart X - ds_block_start X)) (cs_avail_in (ds_strm X))) by lia.
    assert (ELV : sb_lastv X flush = if (flush =? Z_FINISH) && (sb_len X - (ds_strstart X - ds_block_start X) =? cs_avail_in (ds_strm X)) then 1 else 0).
    { unfold sb_lastv. rewrite ELEFT, wrap32_mod, (Z.mod_small (_ + _)) by lia.
      repeat match goal with |- context[?a =? ?b] => destruct (Z.eqb_spec a b) end; cbn; try reflexivity; lia. }
    zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + zstep. rewrite ?sto_c72 by lia. zstep. rewrite ?land_ifs, ?(seqz_f4 flush HFL). first [ rewrite <- ELV | lazymatch goal with |- evt _ _ ?G => fail 100 "PROBEL" G end ].
      zstep. zstep. zstep. zstep. zstep.
      unfold KEMT in KE. first [ eapply KE; [| exact W0] | lazymatch goal with |- evt _ _ ?G => fail 100 "PROBEKE" G end ].
      rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH).
      unfold sb_brk. replace (sb_len X <? 32768) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + zstep. zstep. rewrite ?(seqz_f4 flush HFL). zstep. zstep. zstep. zstep.
      rewrite brk_val.
      assert (EBRK : sb_broke X flush 32768 = sb_brk X flush 32768).
      { rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH). reflexivity. }
      assert (EBK : sb_brk X flush 32768 = ((sb_len X =? 0) && negb (flush =? Z_FINISH) || (flush =? Z_NO_FLUSH)
                      || negb (sb_len X =? ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)))).
      { unfold sb_brk. replace (sb_len X <? 32768) with true by (symmetry; apply Z.ltb_lt; lia). rewrite ELEFT, wrap32_mod, (Z.mod_small (_ + _)) by lia. reflexivity. }
      destruct ((0 <? flush) && (sb_len X - (ds_strstart X - ds_block_start X) =? cs_avail_in (ds_strm X)) && ((flush =? Z_FINISH) || (0 <? sb_len X))) eqn:EB.
      * zstep. brF. zstep. zstep. rewrite ?land_ifs, ?(seqz_f4 flush HFL). first [ rewrite <- ELV | lazymatch goal with |- evt _ _ ?G => fail 100 "PROBEL2" G end ].
        zstep. zstep. zstep. zstep. zstep.
        unfold KEMT in KE. eapply KE; [| exact W0]. rewrite EBRK, EBK. clear -EB HFL RL1. bcl EB.
      * zstep. brT. unfold KBRK in KB. eapply KB; [| exact W0]. rewrite EBRK, EBK. clear -EB HFL RL1. bcl EB.
  - assert (ELV0 : sb_lastv X flush = 0).
    { unfold sb_lastv. rewrite ELEFT, wrap32_mod, (Z.mod_small (_ + _)) by lia.
      replace (sb_len X =? _) with false by (symmetry; apply Z.eqb_neq; lia). rewrite andb_false_r. reflexivity. }
    assert (EBRK : sb_broke X flush 32768 = sb_brk X flush 32768).
    { rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH). reflexivity. }
    zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + zstep. zstep. rewrite ?(seqz_f4 flush HFL). zstep. zstep. zstep. zstep. rewrite ?Z.land_0_r, ?Z.land_0_l. zstep. brT.
      unfold KBRK in KB. eapply KB; [| exact W0]. rewrite EBRK. unfold sb_brk.
      replace (sb_len X <? 32768) with true by (symmetry; apply Z.ltb_lt; lia). rewrite ELEFT, wrap32_mod, (Z.mod_small (_ + _)) by lia.
      repeat match goal with |- context[?a =? ?b] => destruct (Z.eqb_spec a b) end; cbn; try reflexivity; exfalso; lia.
    + zstep. zstep. rewrite ?(seqz_f4 flush HFL). zstep. rewrite ?Z.land_0_r, ?Z.land_0_l.
      zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) => let R' := eval cbv beta in R in idtac end.
      unfold KEMT in KE. rewrite ELV0 in KE. eapply KE; [| exact W0]. rewrite EBRK. unfold sb_brk.
      replace (sb_len X <? 32768) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Local Ltac swr X := rewrite ?(bv_swrap32_id (cs_avail_out (ds_strm X) - sb_hdr X)), ?(bv_swrap32_id (65535 - (ds_strstart X - ds_block_start X))),
     ?(bv_swrap32_id (cs_avail_in (ds_strm X) + (ds_strstart X - ds_block_start X))), ?(bv_swrap32_id (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X))) by lia.
Local Ltac fin_tail TL W0 HH EL EL1 := eapply TL; [exact W0 | exact HH | f_equal; rewrite EL, EL1;
     first [ solve [repeat match goal with |- context[?a <? ?b] => destruct (Z.ltb_spec a b) end; lia]
           | solve [destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535);
                    repeat match goal with |- context[?a <? ?b] => destruct (Z.ltb_spec a b) end; lia]
           | lazymatch goal with |- ?g => fail 100 "PROBEFT" g end ] ].

Lemma stoA_head : forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  WI mb X m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
  evt asegs Q
    (MS (stoRA L flush sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x28 x29 x30 x31) F (wz STA_HEAD) fc None m (seg_rom asegs)).
Proof using KE KB have v AM RSTR RBS RAI RAO RBV HFL LV IO BEL LAY SPH LOS LO inp Σ AF RT.
  intros until zresv. intros W. pose proof W as W0. winv_intro W. unfold stoRA, STA_HEAD in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof S_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DST ST. open_A GA. open_D GD.
  pose proof (sb_hdr_eq X RBV) as [EH RH].

  zstep. zstep. sl. zstep. slT.
  zstep. zstep. ck3. zstep. zs. sl.
  zs. zstep. zstep.
  rewrite ?(srliw3h (ds_bi_valid X + 42)) by lia. rewrite <- ?EH.
  zstep. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  {   unfold KBRK in KB. eapply KB; [| exact W0]. rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with true by (symmetry; apply Z.ltb_lt; exact K0). reflexivity. }
  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)) by lia. clear K0.
  zstep. zstep. sl. zstep. zstep. slT.
  zstep. zs. zstep. rd_lo4 GA 152%nat. zs. zstep.
  rewrite ?(bv_swrap32_id (ds_strstart X - ds_block_start X)) by lia.
  pose proof (P.Zg_sto_head.sb_len1_mach X RBS RSTR RAI) as EL1. pose proof (P.Zg_sto_head.sb_len_mach X) as EL. cbv zeta in EL1, EL.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  pose proof (sb_len1_eq X ltac:(lia)) as (_ & RL4 & _).
  zstep. zstep. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  - zstep. swr X. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + fin_tail head_tail W0 HH EL EL1.
    + zstep. fin_tail head_tail W0 HH EL EL1.
  - zstep. zstep. zstep. zstep. sl. zs. zstep. swr X. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + zstep. swr X. zstep. swr X. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * zstep. fin_tail head_tail W0 HH EL EL1.
      * zstep. fin_tail head_tail W0 HH EL EL1.
    + zstep. zstep. swr X. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * fin_tail head_tail W0 HH EL EL1.
      * zstep. fin_tail head_tail W0 HH EL EL1.
Qed.
End HD.
