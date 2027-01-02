(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/A/Z_dresetA.v from cmpb:B/Z_dresetA.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4cfb 0c9470d8384008645e9a81d462cd32cb *)
(* [comment removed for export] *)
(* B14 combined 1.4 (                       , from        's w14b3rw copy md5                                 ;
   after my ASan 1.4 edition W5A/A/Z_dresetA md5                                 ). 1.4's deflateResetKeep
   (       , the same 32-byte frame and 4 saves as 1.3.1) runs 1.3.1's code up to `sw last_flush` with a1 and a2
   swapped (a1 := -2 the return value, a2 the address register: the status cut moves         ->         with
   x11 = -2, x12 = S + 56), then clears gzhead (sd zero,56(s0)), keeps s->matches in s2 across _tr_init when the
   level is 0 (else s2 := 0), calls _tr_init (ra        ), and after it resets matches := s2, block_start :=
   strstart, lookahead := 0, prev_length := match_length := 2, match_available := 0 (deflate.c 1.4).
   rk_w1: entry to the _tr_init call, with the premise ds_gzhead s = 0 (the model keeps gzhead); s2 leaves as any
   word. rk_w3: from the _tr_init return (       ) to ret over the state: DSTi at Y before, at
   set_matches (rk1A_fields Y) k after (k the low word of s2), as the ASan 1.4 rk_w3. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateInitLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation bsegs := RtImageB.rtb_psegs.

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
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].
Ltac pg := match goal with |- ?g => idtac g end.

Definition ZA_DRESETKEEP : Z := (symaddr Symbols.AsanUbsan.s_deflateResetKeep).
Definition ZA_DRESET : Z := (symaddr Symbols.AsanUbsan.s_deflateReset).

Definition ZA_RK_STACK : Z := 64 + RT_STACK.
Definition ZA_DR_STACK : Z := 96 + RT_STACK.

(* 1.4: the match-state fields deflateResetKeep resets after _tr_init (as the ASan 1.4 edition's rk1A_fields /
   RK1A, the same names: the B and ASan tiers already share this file's names and never meet in one import
   list). lm_init overwrites every one of them. *)
Definition rk1A_fields (x : deflate_state) : deflate_state :=
  set_prev_length (set_lookahead (set_match_available (set_match_length (set_block_start x (ds_strstart x mod 2 ^ 32)) 2) 0) 0) 2.
Definition RK1A (s : deflate_state) : deflate_state := rk1A_fields (tr_init (RK0 s)).

Lemma LM_rk1A_fields : forall x, LM (rk1A_fields x) = LM x.
Proof. intros x. destruct x. reflexivity. Qed.
Lemma LM_RK1A : forall s, LM (RK1A s) = LM (tr_init (RK0 s)).
Proof. intros s. apply LM_rk1A_fields. Qed.
Lemma set_matches_idA : forall y k, ds_matches y = 0 -> set_matches (set_matches y k) 0 = y.
Proof. intros y k H. destruct y. cbn in H. subst. reflexivity. Qed.
Lemma LM_RK1mA : forall x k, LM (tr_init (RK0 x)) = LM (set_matches (set_matches (RK1A x) k) 0).
Proof. intros x k. rewrite set_matches_idA by reflexivity. symmetry. apply LM_RK1A. Qed.
Lemma dlens_rk1A_sm : forall y k, dlens y -> dlens (set_matches (rk1A_fields y) k).
Proof. intros y k H. destruct y. destruct H. constructor; cbn in *; assumption. Qed.

Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

Definition zs_rawA (As ni ai ti no ao to : Z) (p1 p2 : list byte) (msg : word) (dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 msg; C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition rkA_saved (s2 s1 s0 ra : word) : list cell := [C8 s2; C8 s1; C8 s0; C8 ra].

Definition rk_W (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE)].

Section RK.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section W.
Variables (Σ : rts RT) (L : dlay) (s : deflate_state) (lo sp : Z).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg dt : word) (p3 : list byte) (adl resv : word).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 208 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch (rk_W L lo sp) me m' -> wmono bsegs me m' -> ART RT Σ m'.

Hypothesis CHK : deflateStateCheck s = false.
Hypothesis WR : 0 <= ds_wrap s <= 1.

Lemma RK_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma rk_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me ->
  DSTi haI bsegs me L s -> rw_cells bsegs me S (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv) -> zsh bsegs me S 14 ->
  ds_gzhead s = 0 ->   (* 1.4: deflateResetKeep clears gzhead; the model keeps it *)
  evt bsegs (fun ms => exists (m3 : mem) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) F' (fc' : fcsr0),
      ms = MS (mkR (wz (symaddr (Symbols.AsanUbsan.s_deflateResetKeep + 0x2e4))) (wz (sp + -32)) gp tp x5 x6 x7 (wz
        (dl_As L)) (wz SHB) (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
                   x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F' (wz ZA_TR_INIT) fc' None m3 (seg_rom bsegs)
      /\ munch (rk_W L lo sp) me m3 /\ wmono bsegs me m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo (sp + -32)
      /\ rw_cells bsegs m3 (sp + -32) (rkA_saved s2 s1 s0 ra)
      /\ rw_cells bsegs m3 S (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv) /\ zsh bsegs m3 S 14
      /\ DSTi haI bsegs m3 L (RK0 s))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DRESETKEEP) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM CHK WR.
  intros until fc. intros STK MI CC ST ZS ZSH HGZ. unfold ZA_DRESETKEEP, rkA_saved, ZA_TR_INIT. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RK_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU32 : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
  assert (STR : 0 <= ds_status s < 2^31) by lia.
  pose proof (munch_refl (rk_W L lo sp) me) as MU. pose proof (wmono_refl bsegs me) as WM. unfold rk_W in MU, AM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me) as MUf.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS.
  open_DST ST. open_A GA.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 32%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 32 _ [] [8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 5 zstep.

  zstep. zstep. brF. zstep. al8 (dl_S L). gF.

  zstep. zstep. clear G1. zstep.

  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. al8 (dl_As L). gF.
  ck3. sl. zstep. zstep. brF.

  zstep. ck3. sl. zs.

  (*        : the status check (the bitmask at        ; 42 / 666 at        ); 1.4: a1 = -2, a2 = S + 56 *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (evt_cut bsegs (fun ms' => exists x15' x16' : word,
      ms' = MS (mkR ra (wz (sp + -32)) gp tp t0 t1 t2 s0 (wz SHB) (wz (dl_S L)) (wz (-2)) (wz (dl_S L + 56)) (wz (ds_status s))
                    (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) x15' x16' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                      (wz (symaddr (Symbols.AsanUbsan.s_deflateResetKeep + 0xdc))) fc None mm (seg_rom bsegs))) end.
  { destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
    - zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
  intros ms' (x15' & x16' & ->).

  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zs.

  zstep. sl. zstep. gF. zstep. al8 (dl_As L). gF.

  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. ck3. sl. zs.
  zstep. zstep. zs.

  zstep. zstep. sl. zs.
  zstep. brT. zs. zstep. zstep. zstep. brF. zstep. zstep.
  ck3. sl. zstep. zstep. zs.
  zstep. brT. zstep. zstep. zstep. zstep.

  call (adler32_null_specA (sp + -32) lo 0 0).
  1:{ assumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ assumption. }

  zstep. ck3. sl. zs.                    (*        : strm->adler *)
  zstep. ck3. sl. zstep. zstep. zs.      (*                                ; sw last_flush *)
  ck3. sl. zs.                           (*        : 1.4 sd zero,gzhead *)
  zstep. ck3. sl. zstep.                 (*               ,level *)
  tr_groupsA MUf.
  pose proof GD as GD0. destruct GD0 as (hD0 & hD1 & hD2 & hD3 & hD4 & GD0). unfold dsD_cells in GD0.
  (*                : level 0 keeps matches in s2 across _tr_init (lui; addw; add; check; lw), else s2 := 0 *)
  zstep. if_cases KL; [ zstep; zstep; zstep; ck3; sl; zstep | zstep; zstep ].
  all: zstep; zstep.                     (*                                 *)
  all: apply evt_done; eexists; do 17 eexists.
  all: split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [assumption|]; split; [exact FR|].
  all: split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|]; split; [assumption|].
  all: constructor; [ | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
               | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lens LENS | exact LAY0 ].
  all: do 5 eexists; unfold dsA_cells, RK0; dsred; rewrite ?HGZ;
       replace (ds_wrap s =? 2) with false by (symmetry; apply Z.eqb_neq; lia); unfold INIT_STATE.
  all: close_cells GA.
Qed.

Let W3 := [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)].

(* 1.4: from the _tr_init return (       ) to ret. The new stores: matches := s2 (lui; addw 0x728; add; check; sw),
   block_start := strstart (lwu 172; sd 152), lookahead := 0 (180), prev_length := 2 (184), match_length := 2 (160),
   match_available := 0 (168; li a1,0 before it); then mv a0,a1, the 4 restores, add sp,32, ret. The state leaves as
   rk1A_fields Y with matches the low word of s2 ([k]). *)
Lemma rk_w3 : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 ra : word) F (fc : fcsr0) (m4 : mem) (Y : deflate_state),
  mem_inv bsegs m4 -> rw_cells bsegs m4 (sp + -32) (rkA_saved s2 s1 s0 ra) -> stk bsegs m4 lo (sp + -32) ->
  (forall m', munch W3 m4 m' -> wmono bsegs m4 m' -> ART RT Σ m') ->
  DSTi haI bsegs m4 L Y ->
  evt bsegs (fun ms => exists (m5 : mem) (a1 a2 a3 a4 a5 a6 a7 : word) (k : Z),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (ret_pc ra) fc None m5 (seg_rom bsegs)
      /\ stk bsegs m5 lo sp /\ munch W3 m4 m5 /\ wmono bsegs m4 m5 /\ mem_inv bsegs m5
      /\ DSTi haI bsegs m5 L (set_matches (rk1A_fields Y) k))
    (MS (mkR (wz (symaddr (Symbols.AsanUbsan.s_deflateResetKeep + 0x2e4))) (wz (sp + -32)) gp tp x5 x6 x7 (wz (dl_As L))
      (wz SHB) x10 x11 x12 x13 x14 x15 x16 x17 x18
             s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
        F (wz (symaddr (Symbols.AsanUbsan.s_deflateResetKeep + 0x2e4))) fc None m4 (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV.
  clear AM CHK WR. intros until Y. intros MI FR STK AM3 ST. unfold rkA_saved in *. subst S W3.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RK_INs as INs.
  assert (EU32 : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m4) as MU. pose proof (wmono_refl bsegs m4) as WM.
  open_DST ST. open_A GA. destruct GD as (hD0 & hD1 & hD2 & hD3 & hD4 & GD). unfold dsD_cells in GD.
  zhide.
  zstep. zstep. zstep. ck3. sl. zs.      (*        : matches := s2 *)
  zstep. ck3. sl.                        (*        : check s0+172 *)
  zstep. ck3. sl.                        (*        : check s0+152 *)
  zstep. zstep. zs.                      (*        : lwu strstart; add a0,s0,180; sd block_start *)
  ck3. sl. zs.                           (*        : lookahead := 0 *)
  zstep. ck3. sl. zstep. zstep. zs.      (*                       ; check; li a1,2; add a0,s0,160; prev_length := 2 *)
  ck3. sl. zs.                           (*        : match_length := 2 *)
  zstep. ck3. sl. zstep. zs.             (*                       ; check; li a1,0; match_available := 0 *)
  do 6 zstep. release_frame FR STK sp. zstep.
  tr_groupsA MU.
  apply evt_done. eexists. do 7 eexists.
  lazymatch type of GD with rw_cells _ _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: C4 ?w :: _) => exists (bv_unsigned w) end.
  split; [reflexivity|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  constructor; [ | exact GB | exact GC | | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
               | exact Gwin | exact Gprev | exact Ghead | exact Gpend | apply dlens_rk1A_sm; exact LENS | exact LAY0 ].
  - do 5 eexists. unfold dsA_cells, rk1A_fields. dsred. close_cells GA.
    (* block_start := lwu strstart: the zero-extended low word *)
    unfold zx32. f_equal. rewrite unsigned_lit_wrap. apply Z.mod_mod_divide. exists 4294967296. reflexivity.
  - do 5 eexists. unfold dsD_cells, rk1A_fields. dsred. close_cells GD.
Qed.
End W.
End RK.
