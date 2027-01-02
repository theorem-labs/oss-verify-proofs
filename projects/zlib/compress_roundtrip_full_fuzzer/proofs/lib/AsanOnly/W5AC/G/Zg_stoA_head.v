(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_head.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_head.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta b224ed11172b29d098585eafc6a8175b *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  Asan.P.Zg_sto_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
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

(* 1.4 (mmap-port           ): last = (flush - 4 == 0) & eq, computed as seqz then and (        /        ) *)
Lemma lastA14 : forall flush b, 0 <= flush <= 5 ->
  Z.land (Z.b2z ((flush + -4) mod 18446744073709551616 <? 1)) (Z.b2z b) = (if (flush =? 4) && b then 1 else 0).
Proof.
  intros flush b H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; destruct b; reflexivity.
Qed.

(* 1.4: the T254 test a2 = (flush != 0) & eq & ((flush - 4 == 0) | (len != 0)) (        ..        ) *)
Lemma t254A14 : forall flush b len, 0 <= flush <= 5 -> 0 <= len ->
  Z.land (Z.land (Z.b2z (0 <? flush)) (Z.b2z b)) (Z.lor (Z.b2z ((flush + -4) mod 18446744073709551616 <? 1)) (Z.b2z (0 <? len)))
  = (if negb (flush =? 0) && b && ((flush =? 4) || (0 <? len)) then 1 else 0).
Proof.
  intros flush b len H Hl.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; destruct b; destruct (0 <? len); reflexivity.
Qed.

(* 1.4: the eq flag (len - left) == avail_in is seqz (xor ..) (        /        ) *)
Lemma eqA14 : forall a b, 0 <= a -> 0 <= b -> Z.b2z (Z.lxor a b <? 1) = Z.b2z (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|N].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (NZ : Z.lxor a b <> 0) by (intro E; apply Z.lxor_eq in E; contradiction).
    assert (P : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
    replace (Z.lxor a b <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Ltac bool_lia :=
  repeat match goal with
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  end; lia.

Section HD.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVS L wsG hsG lbG flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma S_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

(* mmap-port             the 1.4 head (        ..        ;                     ). The loop keeps flush in s4 (x20),
   the break flag is s0 = 1 (x8), and nothing is stored between the length tests and the _tr_stored_block call. *)
Variables (mb : mem) (X : deflate_state) (Q : machine_state -> Prop).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis AM : forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m'.
Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.

Definition KBRK : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m' j168 j192 j200 zp1 zp2 zp3 zresv ->
    evt asegs Q (MS (stoRA L sp gp tp y1 y5 y6 y7 (wz 1) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz flush) y21 y24 y28 y29 y30 y31) F (wz STA_BRK) fc None m' (seg_rom asegs)).

Definition KEMT : Prop :=
  forall (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m' j168 j192 j200 zp1 zp2 zp3 zresv ->
    evt asegs Q (MS (mkR (wz STA_TSB1_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz (sb_lastv X flush)) (wz (dl_As L + 96)) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
                         y14 y15 y16 y17 (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
                         (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_TR_STORED_BLOCK_G) fc None m' (seg_rom asegs)).

Hypothesis KB : sb_broke X flush (mbG wsG lbG) = true -> KBRK.
Hypothesis KE : sb_broke X flush (mbG wsG lbG) = false -> KEMT.

Lemma head_emitA : forall (x1 x5 x6 x7 w10 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  WI mb X m j168 j192 j200 zp1 zp2 zp3 zresv -> sb_hdr X <= cs_avail_out (ds_strm X) -> sb_broke X flush (mbG wsG lbG) = false ->
  w10 = wz (Z.b2z (sb_len X =? v)) ->
  evt asegs Q
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz 1) (wz (dl_As L + 96)) w10 (wz (flush + -4)) x12 x13 x14 x15 x16 x17
               (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
               (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz 0x8e290) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros W HH NB E10. subst w10. pose proof W as W0. winv_intro W.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  zstep. zstep. zstep. zstep. zstep. zstep.
  assert (ELV : (if (flush =? 4) && (sb_len X =? v) then 1 else 0) = sb_lastv X flush).
  { unfold sb_lastv, Z_FINISH. rewrite (P.Zg_sto_head.sb_left_eq' X RBS RSTR). subst v. rewrite wrap32_mod, Z.mod_small by lia. reflexivity. }
  rewrite (lastA14 flush (sb_len X =? v) HFL), ELV.
  zstep.
  unfold KEMT in KE. eapply (KE NB _ _ _ _ _ _ _ _ _ _ _ F fc m j168 j192 j200 zp1 zp2 zp3 zresv). exact W0.
Qed.

Lemma head_t254A : forall (x1 x5 x6 x7 w10 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  WI mb X m j168 j192 j200 zp1 zp2 zp3 zresv -> sb_hdr X <= cs_avail_out (ds_strm X) -> sb_len X < (mbG wsG lbG) ->
  w10 = wz (Z.b2z (sb_len X =? v)) ->
  evt asegs Q
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz 1) (wz (dl_As L + 96)) w10 (wz (flush + -4)) x12 x13 x14 x15 x16 x17
               (wz (sb_len X)) (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
               (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz 0x8e274) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros W HH HLEN E10. subst w10. pose proof W as W0. winv_intro W.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (t254A14 flush (sb_len X =? v) (sb_len X) HFL ltac:(lia)).
  assert (EBRK : sb_brk X flush (mbG wsG lbG) = (((sb_len X =? 0) && negb (flush =? Z_FINISH)) || (flush =? Z_NO_FLUSH) || negb (sb_len X =? v))).
  { unfold sb_brk. replace (sb_len X <? (mbG wsG lbG)) with true by (symmetry; apply Z.ltb_lt; exact HLEN). cbn [andb].
    rewrite (P.Zg_sto_head.sb_left_eq' X RBS RSTR). subst v. rewrite (wrap32_mod), Z.mod_small by lia. reflexivity. }
  assert (EBROKE : sb_broke X flush (mbG wsG lbG) = sb_brk X flush (mbG wsG lbG)).
  { rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH). reflexivity. }
  unfold Z_FINISH, Z_NO_FLUSH in EBRK.
  destruct (negb (flush =? 0) && (sb_len X =? v) && ((flush =? 4) || (0 <? sb_len X))) eqn:C.
  - if_false.
    apply (head_emitA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH); [| reflexivity].
    rewrite EBROKE, EBRK.
    destruct (flush =? 0) eqn:E1; destruct (sb_len X =? v) eqn:E2; destruct (flush =? 4) eqn:E3; destruct (0 <? sb_len X) eqn:E4;
      destruct (sb_len X =? 0) eqn:E5; cbn in C |- *; try discriminate; try reflexivity; bool_lia.
  - if_true. unfold KBRK in KB. eapply KB; [| exact W0]. rewrite EBROKE, EBRK.
    destruct (flush =? 0) eqn:E1; destruct (sb_len X =? v) eqn:E2; destruct (flush =? 4) eqn:E3; destruct (0 <? sb_len X) eqn:E4;
      destruct (sb_len X =? 0) eqn:E5; cbn in C |- *; try discriminate; try reflexivity; bool_lia.
Qed.

(* 1.4: from         (len in s2, strm in a1) through bgeu len,left and the min_block tests to EMIT / T254 *)
Lemma head_tailA : forall (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 w18 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  WI mb X m j168 j192 j200 zp1 zp2 zp3 zresv -> sb_hdr X <= cs_avail_out (ds_strm X) -> w18 = wz (sb_len X) ->
  evt asegs Q
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz 1) (wz (dl_As L + 96)) x10 (wz (dl_S L)) x12 x13 x14 x15 x16 x17
               w18 (wz (ds_strstart X - ds_block_start X)) (wz flush) (wz (ds_strstart X)) (wz (ds_block_start X)) (wz (gsh (dl_As L)))
               (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz 0x8e22c) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros W HH E18. subst w18. pose proof W as W0. winv_intro W.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof S_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA. open_D GD.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - (* len >= left:         *)
    zstep. ck3. sl. zs. zs. zstep. zstep. zstep. zstep.
    assert (E1 : wz (Z.b2z (Z.lxor (sb_len X - (ds_strstart X - ds_block_start X)) (cs_avail_in (ds_strm X)) <? 1)) = wz (Z.b2z (sb_len X =? v))).
    { rewrite eqA14 by lia. f_equal. f_equal. apply Bool.eq_iff_eq_true. rewrite !Z.eqb_eq. subst v. lia. }
    zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    + apply (head_emitA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH); [| exact E1].
      rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH).
      unfold sb_brk. replace (sb_len X <? (mbG wsG lbG)) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + apply (head_t254A x1 x5 x6 x7 _ _ _ _ x15 x16 x17 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH ltac:(lia) E1).
  - (* len < left:        , a0 = 0 *)
    assert (E0 : wz 0 = wz (Z.b2z (sb_len X =? v))) by (replace (sb_len X =? v) with false by (symmetry; apply Z.eqb_neq; subst v; lia); reflexivity).
    zstep. zstep. zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    + apply (head_t254A x1 x5 x6 x7 _ _ _ _ x15 x16 x17 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH ltac:(lia) E0).
    + zstep.
      apply (head_emitA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH); [| exact E0].
      rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH).
      unfold sb_brk. replace (sb_len X <? (mbG wsG lbG)) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma stoA_head : forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  WI mb X m j168 j192 j200 zp1 zp2 zp3 zresv ->
  evt asegs Q
    (MS (stoRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_HEAD) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros W. pose proof W as W0. winv_intro W. unfold stoRA, STA_HEAD in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof S_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA. open_D GD.
  pose proof (sb_hdr_eq X RBV) as [EH RH].

  zstep. zstep. sl. zstep. slT.
  zstep. zstep. ck3. zstep. zs. sl.
  zs. zstep. zstep.
  zstep. zstep.
  (* 1.4: add (not addw) then srlw: bv_swrap 32 (bv_wrap 32 (bi_valid + 42) >> 3) *)
  replace (bv_wrap 32 (ds_bi_valid X + 42)) with (ds_bi_valid X + 42) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; rewrite Z.mod_small by lia; reflexivity).
  rewrite (Z.shiftr_div_pow2 (ds_bi_valid X + 42) 3) by lia. rewrite (bv_swrap32_id ((ds_bi_valid X + 42) / 2^3)) by lia. rewrite <- EH.
  if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  {   unfold KBRK in KB. eapply KB; [| exact W0]. rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with true by (symmetry; apply Z.ltb_lt; exact K0). reflexivity. }
  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)) by lia. clear K0.
  pose proof (P.Zg_sto_head.sb_len1_mach X RBS RSTR RAI) as EL1. pose proof (P.Zg_sto_head.sb_len_mach X) as EL. fold v in EL1. fold have in EL.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).

  zstep. zstep. sl. zstep. zstep. slT.
  zstep. zs. zstep. rd_lo4 GA 152%nat. zs.
  zs. zstep. zstep. zstep.
  if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  - (* left > 65534: len1 = 65535 (       ) *)
    replace (v <? 65535) with false in EL1 by (symmetry; apply Z.ltb_ge; subst v; lia).
    zs. rewrite ?(bv_swrap32_id (cs_avail_out (ds_strm X) - sb_hdr X)) by lia. fold have.
    zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + assert (ELEN : sb_len X = 65535) by (rewrite EL, EL1; destruct (Z.ltb_spec have 65535); lia).
      apply (head_tailA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 _ x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH). rewrite ELEN. reflexivity.
    + zstep. assert (ELEN : sb_len X = have) by (rewrite EL, EL1; destruct (Z.ltb_spec have 65535); lia).
      apply (head_tailA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 _ x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH). rewrite ELEN. reflexivity.
  - (* left <= 65534:         *)
    zstep. ck3. sl. zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + (* avail_in < 65535 - left: len1 = v (       ) *)
      replace (v <? 65535) with true in EL1 by (symmetry; apply Z.ltb_lt; subst v; lia).
      zs. zs. rewrite ?(bv_swrap32_id (cs_avail_out (ds_strm X) - sb_hdr X)) by lia. fold have.
      zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * (* v >= have:                  *)
        zstep. assert (ELEN : sb_len X = have) by (rewrite EL, EL1; destruct (Z.ltb_spec have v); lia).
        apply (head_tailA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 _ x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH). rewrite ELEN. reflexivity.
      * (* v < have:                   *)
        zstep. assert (ELEN : sb_len X = v) by (rewrite EL, EL1; destruct (Z.ltb_spec have v); lia).
        apply (head_tailA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 _ x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH).
        rewrite ELEN. subst v. rewrite ?bv_swrap32_id by lia. f_equal. lia.
    + (* len1 = 65535 (       ) *)
      replace (v <? 65535) with false in EL1 by (symmetry; apply Z.ltb_ge; subst v; lia).
      zstep. zs. rewrite ?(bv_swrap32_id (cs_avail_out (ds_strm X) - sb_hdr X)) by lia. fold have.
      zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * assert (ELEN : sb_len X = 65535) by (rewrite EL, EL1; destruct (Z.ltb_spec have 65535); lia).
        apply (head_tailA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 _ x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH). rewrite ELEN. reflexivity.
      * zstep. assert (ELEN : sb_len X = have) by (rewrite EL, EL1; destruct (Z.ltb_spec have 65535); lia).
        apply (head_tailA x1 x5 x6 x7 _ _ _ _ x15 x16 x17 _ x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv W0 HH). rewrite ELEN. reflexivity.
Qed.
End HD.
Arguments KBRK : clear implicits. Arguments KBRK {ALLOC}.
Arguments KEMT : clear implicits. Arguments KEMT {ALLOC}.
