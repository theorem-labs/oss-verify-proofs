(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_irep Z_ikit Z_ireset2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface Zlib_iface Zh_kit ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Z_iinitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac irb_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac irb_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; irb_br_norm; solve_cond_rec] end.
Local Ltac irb_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; irb_br_norm; solve_cond_rec] end.
Local Ltac irb_pc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "IRB_PC" pc end.
Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | irb_false ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | irb_true ] | _ => idtac end.
Local Ltac irb_beq := vm_compute;
  repeat (lazymatch goal with |- _ :: _ = _ :: _ => apply (f_equal2 (@cons _)); [apply bv_eq; vm_compute; reflexivity|] end);
  reflexivity.
Local Ltac irb_chk := zstep; zstep; zstep; zstep; zstep; bf.

Definition ZB_IRESET2 : Z := 0x9e658.

Definition ireset14B_post_st (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 jdt; C8 (wz 1); CB 8 jrs])
    /\ zsh bsegs m' S 14
    /\ rw_cells bsegs m' As (ireset14_post S As)
    /\ rw_cells bsegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)].

Lemma irb_cells_congr : forall m A cs cs', cells_bytes cs = cells_bytes cs' ->
  cells_size cs = cells_size cs' -> cells_wf cs' -> rw_cells bsegs m A cs -> rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' Hb Hs Hw Hr.
  unfold rw_cells, cells_at, wr_at in *.
  destruct Hr as [[_ Hb0] Hwr].
  rewrite Hs in Hwr. rewrite Hb in Hb0.
  split; [split; [exact Hw | exact Hb0] | exact Hwr].
Qed.

Lemma irb_cells_mid : forall m A pre mid mid' post, cells_bytes mid = cells_bytes mid' ->
  cells_size mid = cells_size mid' -> cells_wf mid' ->
  rw_cells bsegs m A (pre ++ mid ++ post) -> rw_cells bsegs m A (pre ++ mid' ++ post).
Proof.
  intros m A pre mid mid' post Hb Hs Hw H.
  apply (irb_cells_congr m A (pre ++ mid ++ post)); [rewrite !cells_bytes_app, Hb; reflexivity| rewrite !cells_size_app, Hs; reflexivity| | exact H].
  destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [H1 H23]. apply cells_wf_app in H23. destruct H23 as [_ H3].
  apply cells_wf_app. split; [exact H1|]. apply cells_wf_app. split; [exact Hw| exact H3].
Qed.

Definition irb_saved2 (s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition irb_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section IRB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition IRB_PRE (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte) (sp : word) (m : mem) : Prop :=
  stk bsegs m lo (bv_unsigned sp) /\ lo + 144 + 64 <= bv_unsigned sp /\ 0x7fff7f800000 <= lo /\ bv_unsigned sp + 16 <= 2^47
  /\ client_consts m /\ mem_inv bsegs m
  /\ S mod 8 = 0 /\ 0x61d000 <= S /\ S + 112 <= lo /\ (S + 112 <= shad S \/ shad S + 14 <= S)
  /\ 0 < As /\ As mod 16 = 0 /\ (As + 7176 <= 0x10000 \/ 0x61d000 <= As) /\ As + 7176 <= lo /\ (As + 7176 <= shad S \/ shad S + 14 <= As)
  /\ (S + 112 <= As \/ As + 7176 <= S)
  /\ ART RT Σ m /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ In (As, 7176) (rt_live RT Σ)
  /\ In (f, k) (rt_frames RT Σ) /\ f <= S /\ S + 112 <= f + fs_size k - 8
  /\ rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs])
  /\ zsh bsegs m S 14
  /\ rw_cells bsegs m As (Z_iinitA.irB_pre S) /\ rw_cells bsegs m (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)].

Lemma irb_AM : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo sp : Z) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> sp + 16 <= 2^47 -> In (As, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  forall m', munch [(lo, sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF.
  intros Σ f k S As lo sp m HA LOW SPH IN INf fS Sf m' MU' WM'.
  apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists As, 7176; split; [exact IN| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists As, 7176. split; [exact IN| lia].
Qed.

Lemma ireset2_14B_leg2b : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (j : list byte) (m m1 : mem),
  IRB_PRE Σ f k S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs sp m ->
  mem_inv bsegs m1 ->
  munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m1 -> wmono bsegs m m1 ->
  rw_cells bsegs m1 S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs]) ->
  zsh bsegs m1 S 14 ->
  rw_cells bsegs m1 (As + 7160) [C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0)] ->
  stk bsegs m1 lo (bv_unsigned sp + -144) ->
  rw_cells bsegs m1 (bv_unsigned sp + -144) [CB 40 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m1 As
      [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (sx32 (wz 5)); C4 (wz 5); C4 (wz 0); C4 (wz 0); C4 (wz 0);
       C4 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C4 (wz 0); C4 (wz 0);
       C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
       C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)] ->
  evt bsegs (ireset14B_post_st S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz (-2)) (wz (S + 64)) (wz S) (wz As) (wz (As + 8))
             (wz (bv_swrap 32 (bv_unsigned (sx32 (wz 16180)) + 18446744073709535436))) (wz (Z.shiftr (As + 8) 3 + SHB)) (wz 31) (wz (-16180)) (wz 32)
             (wz (S + 72)) (wz (S + 56)) (wz (As + 68)) (wz (As + 64)) (wz (Z.shiftr (As + 64) 3 + SHB)) (wz SHB) (wz (Z.shiftr (S + 64) 3 + SHB))
             (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz As) t3 t4 t5 t6)
        F (wz 647660) fc None m1 (seg_rom bsegs)).
Proof.
  intros until m1. intros PRE MI MU WM CELLS ZS GT ST FR GA.
  destruct PRE as (ST0 & LOSP & LOS & SPH & CC & MI0 & S8 & SHI & SLO & SHS & As0 & As16 & AsHI & AsLO & AsSH & SAs
                   & HA & LOW & IN & INf & fS & Sf & CELLS0 & ZS0 & GA0 & GT0).
  clear ST0 CC MI0 CELLS0 ZS0 GA0 GT0.
  unfold ZA_ZCALLOC, ZA_ZCFREE in *.
  pose proof ST as (STa & STb & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range S ltac:(lia)) as SRS. pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRS, SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  assert (A8 : As mod 8 = 0) by (clear - As16; Z.div_mod_to_equations; lia).
  pose proof (irb_AM Σ f k S As lo (bv_unsigned sp) m HA LOW SPH IN INf fS Sf) as AM.
  unfold zs_pub in CELLS. cbn [app] in CELLS.
  zhide.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. lstep.
  irb_pc.
  zstep. zstep. bf.
  zstep. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. lstep.
  irb_chk. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. zstep. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. bf. zstep. lstep.
  irb_chk. zstep. zstep. lstep.
  irb_pc.
  zstep.
  do 13 zstep.
  zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep.
  irb_pc.
  assert (E5 : sx32 (wz 5) = wz 5) by reflexivity. rewrite ?E5 in GA, CELLS.
  assert (EAD : Z.land (bv_unsigned (zx32 (wz 5))) 1 = 1) by reflexivity. rewrite ?EAD in CELLS.
  apply (irb_cells_mid _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)] [C8 (wz 16180)]) in GA; [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  apply (irb_cells_mid _ As [C8 (wz S); C8 (wz 16180); C4 (wz 5); C4 (wz 5)] [C4 (wz 0); C4 (wz (-1))] [C8 (wz (-4294967296))]) in GA;
    [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  apply (irb_cells_mid _ As [C8 (wz S); C8 (wz 16180); C4 (wz 5); C4 (wz 5); C8 (wz (-4294967296)); C4 (wz 32768); C4 (wz 0);
                             C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15)] [C4 (wz 0); C4 (wz 0)] [C8 (wz 0)]) in GA;
    [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GA.
  apply (irb_cells_mid _ (As + 7160) [] [C4 (wz 1); C4 (wz (-1))] [C8 (wz 18446744069414584321)]) in GT; [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GT.
  apply evt_done. unfold ireset14B_post_st. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [unfold zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS|].
  split; [exact ZS|]. split; [unfold ireset14_post; exact GA| exact GT].
Qed.

Lemma ireset2_14B_leg2 : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m m0 : mem),
  IRB_PRE Σ f k S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs sp m ->
  mem_inv bsegs m0 -> stk bsegs m0 lo (bv_unsigned sp) ->
  munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m0 -> wmono bsegs m m0 ->
  rw_cells bsegs m0 S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs]) ->
  zsh bsegs m0 S 14 ->
  rw_cells bsegs m0 As
      [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C4 (wz 0); C4 (wz 0); C4 (wz 0);
       C4 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C4 (wz 0); C4 (wz 0);
       C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
       C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)] ->
  rw_cells bsegs m0 (As + 7160) [C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0)] ->
  evt bsegs (ireset14B_post_st S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 15) (wz (As + 64)) (wz 0) (wz 8) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz 32)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9df30) fc None m0 (seg_rom bsegs)).
Proof.
  intros until m0. intros PRE MI ST MU WM CELLS ZS GA GT. pose proof PRE as PRE0.
  destruct PRE as (ST0 & LOSP & LOS & SPH & CC & MI0 & S8 & SHI & SLO & SHS & As0 & As16 & AsHI & AsLO & AsSH & SAs
                   & HA & LOW & IN & INf & fS & Sf & CELLS0 & ZS0 & GA0 & GT0).
  clear ST0 CC MI0 CELLS0 ZS0 GA0 GT0.
  unfold ZA_ZCALLOC, ZA_ZCFREE in *.
  pose proof ST as (STa & STb & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range S ltac:(lia)) as SRS. pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRS, SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  assert (A8 : As mod 8 = 0) by (clear - As16; Z.div_mod_to_equations; lia).
  pose proof (irb_AM Σ f k S As lo (bv_unsigned sp) m HA LOW SPH IN INf fS Sf) as AM.
  unfold zs_pub in CELLS. cbn [app] in CELLS.
  zhide.
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zstep. do 7 lstep. do 6 lstep.
  zstep. zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B S S8). zstep. bf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (af_client_consts RT AF Σ mm (AM mm MU WM)) as (G1 & G2 & _ & _) end.
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  zstep. zstep. clear G1. zstep. clear G2.
  irb_pc.
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  zstep. zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  irb_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf.
  zstep. zstep. bf. zstep.
  zstep. bf. zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  irb_chk.
  zstep. zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bt.
  irb_pc.
  irb_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  irb_chk. lstep.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  irb_chk. zstep. zstep. zstep. zstep. bf.
  irb_pc.
  exact (ireset2_14B_leg2b Σ f k S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc (firstn 40 junk) m m1 PRE0 MI MU WM CELLS ZS GT ST FR GA).
Qed.

Lemma ireset2_14B : forall (Σ : rts RT) (f : Z) (k : nat) (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  IRB_PRE Σ f k S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs sp m ->
  evt bsegs (ireset14B_post_st S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 15) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZB_IRESET2) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros PRE. pose proof PRE as PRE0.
  destruct PRE as (ST & LOSP & LOS & SPH & CC & MI & S8 & SHI & SLO & SHS & As0 & As16 & AsHI & AsLO & AsSH & SAs
                   & HA & LOW & IN & INf & fS & Sf & CELLS & ZS & GA & GT).
  unfold ZB_IRESET2, ZA_ZCALLOC, ZA_ZCFREE in *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range S ltac:(lia)) as SRS. pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRS, SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  assert (A8 : As mod 8 = 0) by (clear - As16; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  pose proof (irb_AM Σ f k S As lo (bv_unsigned sp) m HA LOW SPH IN INf fS Sf) as AM.
  unfold zs_pub in CELLS. cbn [app] in CELLS.
  unfold Z_iinitA.irB_pre in GA.
  apply (irb_cells_mid m As [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0)] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GA;
    [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  apply (irb_cells_mid m As [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
                             C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0)] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GA;
    [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GA.
  apply (irb_cells_mid m (As + 7160) [] [C8 (wz 0)] [C4 (wz 0); C4 (wz 0)]) in GT; [| irb_beq| vm_compute; reflexivity| cbn; tauto].
  cbn [app] in GT.
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  zstep. do 9 lstep.
  zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B S S8). zstep. bf.
  zstep. zstep. clear G1. zstep. clear G2.
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. zstep. bf.
  irb_chk. zstep. zstep. bf.
  zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  zstep. zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  irb_chk. zstep. zstep. zstep. zstep. zstep. zstep. bf.
  zstep. zstep. bf. zstep.
  zstep. bf. zstep. zstep. zstep. bf. zstep. zstep. zstep. bt.
  zstep. zstep. zstep. bf.
  zstep. bf. zstep. rewrite ?(Z_iinitA.Zland7_mod8B As A8). zstep. bf.
  irb_chk. zstep. zstep. zstep. bt.
  irb_chk. lstep.
  irb_chk. lstep.
  zstep. zstep. zstep. zstep. bf. lstep.
  irb_chk. lstep.
  do 9 zstep.
  zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep.
  exact (ireset2_14B_leg2 Σ f k S As lo ni ai ti no ao to p1 p2 jdt0 jdt jad jrs ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m m0 PRE0 MI ST MU WM CELLS ZS GA GT).
Qed.
End IRB.
