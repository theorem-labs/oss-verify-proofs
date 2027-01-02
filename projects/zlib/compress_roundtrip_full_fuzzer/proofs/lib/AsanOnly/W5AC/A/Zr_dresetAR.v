(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AC.A.Zr_dresetAR — deflateResetKeep on the ASan round-trip image (       ) at every geometry and wrap
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 4)

    gzio's W5A/A/Z_dresetA.rk_w1 / rk_w2 / rk_w3 over W5AR/A/ZG_drepG's rep (DSTiAG haG) at the state's own sizes and
    the stream's words ([zs_rawRA]), at wrap 0 .. 2 (gzio's: 0 .. 1).  At the gzip wrap the status is
    GZIP_STATE (57) and strm->adler is crc32(0, Z_NULL, 0) = 0 (W5AR/A/Zr_cknullAR.crc32_null_specR); otherwise
    INIT_STATE (42) and adler32(0, Z_NULL, 0) = 1 (adler32_null_specR).
    - [rkR_w1]: entry -> the memset interceptor (strm + 40, 0, 16);
    - [rkR_w2]: memset's return -> _tr_init's entry (data_type, pending, pending_out, wrap, status, the checksum);
    - [rkR_w3]: _tr_init's return -> deflateResetKeep's return.  NEW.
    ASan 1.4 edition (            ,           ), W5A/A/Z_dresetA's 1.4 recipe (        ): 1.4's deflateResetKeep
    (       ) runs 1.3.1's code shifted by +0x12c up to `sw last_flush`, then clears gzhead, keeps s->matches across
    _tr_init when the level is 0, and after _tr_init resets block_start := strstart, lookahead := 0, match_length :=
    prev_length := 2, match_available := 0.  rkR_w1: the memset ra         ->         and the status cut         ->
           .  rkR_w2: the premise ds_gzhead s = 0, the gzhead store and the level branch; s1 leaves as any word.
    rkR_w3: the new stores, from the _tr_init return (       ) to ret; DSTiAG at Y before, at
    set_matches (rk1R_fields Y) k after.  The model lemmas rk1R_fields .. dlens_rk1R_sm are Z_dresetA's rk1A_*, with
    R-local names.  The live chunk is 5968 bytes. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.A.ZAr_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_cknullAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dkitG.slia_W5AR_A_ZG_dkitG. (* slia pin (
  applier): winner W5AR/A/ZG_dkitG.v *)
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
Local Notation wz := (Z_to_bv 64).
Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].

Definition ZA_DRESETKEEP_R : Z := (symaddr Symbols.Asan.s_deflateResetKeep).
Definition ZA_TR_INIT_R : Z := (symaddr Symbols.Asan.s__tr_init).

Lemma state_check_casesR : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

Definition rkR_saved (s4 s3 s2 s1 s0 ra : word) : list cell := [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* 1.4: the match-state fields deflateResetKeep resets after _tr_init (W5A/A/Z_dresetA's rk1A_*, R-local names).
   lm_init overwrites every one of them. *)
Definition rk1R_fields (x : deflate_state) : deflate_state :=
  set_prev_length (set_lookahead (set_match_available (set_match_length (set_block_start x (ds_strstart x mod 2 ^ 32)) 2) 0) 0) 2.
Definition RK1R (s : deflate_state) : deflate_state := rk1R_fields (tr_init (RK0 s)).

Lemma LM_rk1R_fields : forall x, LM (rk1R_fields x) = LM x.
Proof. intros x. destruct x. reflexivity. Qed.
Lemma LM_RK1R : forall s, LM (RK1R s) = LM (tr_init (RK0 s)).
Proof. intros s. apply LM_rk1R_fields. Qed.
Lemma set_matches_idR : forall y k, ds_matches y = 0 -> set_matches (set_matches y k) 0 = y.
Proof. intros y k H. destruct y. cbn in H. subst. reflexivity. Qed.
Lemma LM_RK1mR : forall x k, LM (tr_init (RK0 x)) = LM (set_matches (set_matches (RK1R x) k) 0).
Proof. intros x k. rewrite set_matches_idR by reflexivity. symmetry. apply LM_RK1R. Qed.
Lemma dlens_rk1R_sm : forall y k, dlens y -> dlens (set_matches (rk1R_fields y) k).
Proof. intros y k H. destruct y. destruct H. constructor; cbn in *; assumption. Qed.

Definition rkR_W (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE)].

Section RKR.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section W.
Variables (Σ : rts RT) (L : dlay) (s : deflate_state) (lo sp : Z).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (dt : word) (p3 : list byte) (adl resv : word).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 208 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s).
Hypothesis BEL : dlay_belowAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s)) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch (rkR_W L lo sp) me m' -> wmono asegs me m' -> ART RT Σ m'.

Hypothesis CHK : deflateStateCheck s = false.
Hypothesis WR : 0 <= ds_wrap s <= 2.

Lemma RKR_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma rkR_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0),
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me ->
  DSTiAG haG asegs me L s -> rw_cells asegs me S (zs_rawRA (dl_As L) ni ai ti no ao to p1 p2 dt p3 adl resv) -> zsh
    asegs me S 14 ->
  evt asegs (fun ms => exists (m1 : mem) (x13 x14 : word),
      ms = MS (mkR (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x108)%Z)) (wz (sp + -48)) gp tp t0 t1 t2 (wz (S + 56)) (wz (S + 88)) (wz (S + 40)) (wz 0) (wz 16) x13 x14 a5 a6 a7
                   (wz SHB) (wz S) (wz (Z.shiftr (S + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz e_asan_memset) fc None m1 (seg_rom asegs)
      /\ munch (rkR_W L lo sp) me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -48)
      /\ rw_cells asegs m1 (sp + -48) (rkR_saved s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (zs_rawRA (dl_As L) ni ai 0 no ao to p1 p2 dt p3 adl resv) /\ zsh asegs m1 S 14
      /\ DSTiAG haG asegs m1 L s)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DRESETKEEP_R) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM CHK WR.
  intros until fc. intros STK MI CC ST ZS ZSH. unfold ZA_DRESETKEEP_R, rkR_saved, e_asan_memset. subst S.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RKR_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (state_check_casesR s CHK) as CS. cbv zeta in CS.
  assert (STR : 0 <= ds_status s < 2^31) by lia.
  pose proof (munch_refl (rkR_W L lo sp) me) as MU. pose proof (wmono_refl asegs me) as WM. unfold rkR_W in MU, AM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112)] me) as MUf.
  unfold zs_rawRA, zs_pub, ZG_ZALLOC, ZG_ZFREE in ZS. pose proof al_zalloc_range. pose proof al_zfree_range. cbn [app]
    in ZS.
  pose proof ST as ST'. destruct (stag_A _ _ _ _ _ _ ST') as (h1 & h2 & h3 & h4 & h5 & GA). clear ST'. unfold dsA_cells in GA.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 48%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 7 zstep.
  zstep. zstep. zstep. brF.
  zstep. zstep. clear G1. zstep.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zs.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (evt_cut asegs (fun ms' => exists x13' x14' : word,
      ms' = MS (mkR ra (wz (sp + -48)) gp tp t0 t1 t2 (wz (dl_S L + 56)) s1 (wz (-2)) (wz (dl_S L)) (wz (ds_status s))
                    x13' x14' a5 a6 a7 (wz SHB) s3 (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0xd8)%Z)) fc None mm (seg_rom asegs))) end.
  { destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
    - zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
  intros ms' (x13' & x14' & ->).
  zstep. ck3. sl.
  zstep. zs. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DSTiAG haG asegs mm L s) by (apply (DSTiAG_agree haG asegs me mm L s ST); eapply (ag_blocksAG_munch
      haG); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; slia) end.
  apply evt_done. eexists. exists x13', x14'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact FR|].
  split; [unfold zs_rawRA, zs_pub, ZG_ZALLOC, ZG_ZFREE; cbn [app]; exact ZS|]. split; [assumption| exact ST1].
Qed.

Let W2 := [(lo, sp + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)].

Definition rkRR (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -48)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) (wz S) (wz (Z.shiftr (S + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31.

Lemma rkR_w2 : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (me2 : mem),
  mem_inv asegs me2 -> (forall m', munch W2 me2 m' -> wmono asegs me2 m' -> ART RT Σ m') -> stk asegs me2 lo (sp + -48) ->
  rw_cells asegs me2 S (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 dt p3 adl resv) -> zsh asegs me2 S 14 ->
  DSTiAG haG asegs me2 L s -> ds_gzhead s = 0 ->   (* 1.4: deflateResetKeep clears gzhead; the model keeps it *)
  evt asegs (fun ms => exists (m3 : mem) (x5' x6' x7' x9' x11' x12' x13' x14' x15' x16' x17' x28' x29' x30' x31' : word) F' (fc' : fcsr0),
      ms = MS (rkRR (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x2a0)%Z)) x5' x6' x7' (wz (dl_As L)) x9' (wz (dl_As L)) x11' x12' x13' x14' x15' x16' x17' x28' x29' x30' x31')
              F' (wz ZA_TR_INIT_R) fc' None m3 (seg_rom asegs)
      /\ munch W2 me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3 /\ stk asegs m3 lo (sp + -48)
      /\ rw_cells asegs m3 S (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 2) p3 (wz (if ds_wrap s =? 2 then 0 else 1)) resv)
      /\ zsh asegs m3 S 14
      /\ DSTiAG haG asegs m3 L (RK0 s))
    (MS (rkRR (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x108)%Z)) x5 x6 x7 (wz (S + 56)) (wz (S + 88)) x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x108)%Z)) fc None me2 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV CHK WR.
  clear AM. intros until me2. intros MI AM2 STK ZS ZSH ST HGZ. unfold rkRR, ZA_TR_INIT_R. subst S W2.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RKR_INs as INs.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (state_check_casesR s CHK) as CS. cbv zeta in CS. assert (STR : 0 <= ds_status s < 2^31) by lia. clear CS.
  pose proof (munch_refl [(lo, sp + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_rawRA, zs_pub, ZG_ZALLOC, ZG_ZFREE in ZS. pose proof al_zalloc_range. pose proof al_zfree_range. cbn [app]
    in ZS.
  open_DSTAG ST. geo_openAG GEO. open_A GA.
  pose proof GD as GD0. destruct GD0 as (hD0 & hD1 & hD2 & hD3 & hD4 & GD0). unfold dsD_cells in GD0.
  zhide.
  ck3. sl. zstep. zs.
  zstep. sl. zstep.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. ck3. sl.
  zstep. zstep. zstep. zs.
  zstep. zstep. sl. zs.
  destruct (Z.eqb_spec (ds_wrap s) 2) as [W2E | W2N].
  - (* gzip: GZIP_STATE, crc32(0, Z_NULL, 0) *)
    zstep. brT. zstep. zstep. brT. zstep.
    zstep. ck3. sl. zstep. zs. zstep. zstep. brF.
    zstep. zstep. zstep.
    call (crc32_null_specR (sp + -48) lo 0 0).
    1:{ assumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ assumption. }
    zstep.
    zstep. ck3. sl. zs.                    (* strm->adler *)
    zstep. ck3. sl. zstep. zstep. zs.      (* 1.4: li a1,-2; add a0,s0,56; sw last_flush *)
    ck3. sl. zs.                           (* 1.4: sd zero,gzhead *)
    zstep. ck3. sl. zstep.                 (* 1.4: lw a0,level *)
    (* GD0: the D cells, opened before the first store (so the stores carry it) *)
    (* 1.4 beqz a0: level 0 keeps matches in s1 across _tr_init, else s1 := 0 *)
    zstep. if_cases KL; [ zstep; zstep; zstep; ck3; sl; zstep | zstep; zstep ].
    all: zstep; zstep.                     (* mv a0,s0; jal _tr_init *)
    all: tr_groupsAG MU.
    all: apply evt_done; eexists; do 17 eexists.
    all: split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [assumption|].
    all: split; [rewrite ?W2E; cbn [Z.eqb Pos.eqb]; unfold zs_rawRA, zs_pub, ZG_ZALLOC, ZG_ZFREE; cbn [app]; exact ZS|].
    all: split; [assumption|].
    all: constructor; [ | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
                      | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lensAG LENS | exact LAY0 | exact GEO ].
    all: do 5 eexists; unfold dsA_cells, RK0; dsred; rewrite ?HGZ;
         replace (ds_wrap s =? 2) with true by (symmetry; apply Z.eqb_eq; lia); unfold GZIP_STATE.
    all: close_cells GA.
  - (* raw / zlib: INIT_STATE, adler32(0, Z_NULL, 0) *)
    zstep. brT. zstep. zstep. brF. zstep. zstep.
    zstep. ck3. sl. zstep. zs. zstep. zstep. brT.
    zstep. zstep. zstep.
    call (adler32_null_specR (sp + -48) lo 0 0).
    1:{ assumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ apply (af_client_consts RT AF Σ). apply AM2; assumption. } 1:{ assumption. }
    zstep. ck3. sl. zs.                    (* strm->adler *)
    zstep. ck3. sl. zstep. zstep. zs.      (* 1.4: li a1,-2; add a0,s0,56; sw last_flush *)
    ck3. sl. zs.                           (* 1.4: sd zero,gzhead *)
    zstep. ck3. sl. zstep.                 (* 1.4: lw a0,level *)
    (* GD0: opened before the first store *)
    zstep. if_cases KL; [ zstep; zstep; zstep; ck3; sl; zstep | zstep; zstep ].
    all: zstep; zstep.                     (* mv a0,s0; jal _tr_init *)
    all: tr_groupsAG MU.
    all: apply evt_done; eexists; do 17 eexists.
    all: split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [assumption|].
    all: split; [replace (ds_wrap s =? 2) with false by (symmetry; apply Z.eqb_neq; exact W2N);
                 unfold zs_rawRA, zs_pub, ZG_ZALLOC, ZG_ZFREE; cbn [app]; exact ZS|].
    all: split; [assumption|].
    all: constructor; [ | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
                      | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lensAG LENS | exact LAY0 | exact GEO ].
    all: do 5 eexists; unfold dsA_cells, RK0; dsred; rewrite ?HGZ;
         replace (ds_wrap s =? 2) with false by (symmetry; apply Z.eqb_neq; exact W2N); unfold INIT_STATE.
    all: close_cells GA.
Qed.

Let W3 := [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)].

(* 1.4: from the _tr_init return (       ) to ret (Z_dresetA.rk_w3's script).  The new stores: matches := s1,
   block_start := strstart (lwu 172; sd 152), lookahead := 0 (180), prev_length := 2 (184), match_length := 2 (160),
   match_available := 0 (168); li a0,0 comes before the last store.  The state leaves as rk1R_fields Y with matches
   the low word of s1 ([k]).  Over DSTAG (_tr_init's post) before and after. *)
Lemma rkR_w3 : forall (x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ra : word) F (fc : fcsr0) (m4 : mem) (Y : deflate_state),
  mem_inv asegs m4 -> rw_cells asegs m4 (sp + -48) (rkR_saved s4 s3 s2 s1 s0 ra) -> stk asegs m4 lo (sp + -48) ->
  (forall m', munch W3 m4 m' -> wmono asegs m4 m' -> ART RT Σ m') ->
  DSTAG haG asegs m4 L Y ->
  evt asegs (fun ms => exists (m5 : mem) (a1 a2 a3 a4 a5 a6 a7 : word) (k : Z),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (ret_pc ra) fc None m5 (seg_rom asegs)
      /\ stk asegs m5 lo sp /\ munch W3 m4 m5 /\ wmono asegs m4 m5 /\ mem_inv asegs m5
      /\ DSTAG haG asegs m5 L (set_matches (rk1R_fields Y) k))
    (MS (rkRR (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x2a0)%Z)) x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x2a0)%Z)) fc None m4 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV.
  clear AM CHK WR. intros until Y. intros MI FR STK AM3 ST. unfold rkRR, rkR_saved in *. subst S W2 W3.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RKR_INs as INs.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m4) as MU. pose proof (wmono_refl asegs m4) as WM.
  open_DSTAG ST. geo_openAG GEO. open_A GA. destruct GD as (hD0 & hD1 & hD2 & hD3 & hD4 & GD). unfold dsD_cells in GD.
  zhide.
  zstep. zstep. zstep. ck3. sl. zs.      (*        : matches := s1 *)
  zstep. ck3. sl.                        (*        : check s0+172 *)
  zstep. ck3. sl.                        (*        : check s0+152 *)
  zstep. zstep. zs.                      (*        : lwu strstart; add a0,s0,180; sd block_start *)
  ck3. sl. zs.                           (*        : lookahead := 0 *)
  zstep. ck3. sl. zstep. zstep. zs.      (*                                ; prev_length := 2 *)
  ck3. sl. zs.                           (*        : match_length := 2 *)
  zstep. ck3. sl. zstep. zs.             (*                 ; match_available := 0 *)
  do 7 zstep. release_frame FR STK sp. zstep.
  tr_groupsAG MU.
  apply evt_done. eexists. do 7 eexists.
  lazymatch type of GD with rw_cells _ _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: C4 ?w :: _) => exists (bv_unsigned w) end.
  split; [reflexivity|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  constructor; [ | exact GB | exact GC | | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
               | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lensAG LENS | exact LAY0 | exact GEO ].
  - do 5 eexists. unfold dsA_cells, rk1R_fields. dsred. close_cells GA.
    (* block_start := lwu strstart: the zero-extended low word *)
    unfold zx32. f_equal. rewrite unsigned_lit_wrap. apply Z.mod_mod_divide. exists 4294967296. reflexivity.
  - do 5 eexists. unfold dsD_cells, rk1R_fields. dsred. close_cells GD.
Qed.

End W.
End RKR.
