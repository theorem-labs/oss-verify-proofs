(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzWA Require Import WA_DInit2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Kit IA_Init14S IR14_WW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require IA_Bridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section StmtR.
Variable RT : rt_sig.

(** inflateReset(strm) on a state of any mode (wrap = reqwrap = 6, wbits = reqbits = 15: gzio's / minigzip's), window
    and msg: memset of total_out / msg, the reset's fields, Z_OK; nothing else of the client's changes; the runtime
    state is the same. *)
Definition inflateReset_cpsW14 : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S A Sg ng md msgp : Z) (ni ai ti no ao to : Z) (p1 p2 jrest padT : list byte)
         (vlast vhd vfl vdm vp36 vchk vtot vhead vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144 v148
          v152 v156 vnext vsane vback vwas : word) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz S -> tp = wz TP_A ->
  rw_cells asegs m S (ir14_strm2W ni ai ti no ao to p1 p2 msgp A jrest) ->
  rw_cells asegs m A (ia14_scalW (wz S) md vlast 6 6 vhd vfl vdm vp36 vchk vtot vhead 15 15 vws vwh vwn vp84 vwin vhold
                        vbits vlen voff vext vlc vdc v136 v140 v144 v148 v152 v156 vnext) ->
  rw_cells asegs m (A + 7160) (ia_tail14 vsane vback vwas padT) -> 16180 <= md <= 16211 ->
  In (A, 7176) (rt_live RT Σ) -> In (Sg, ng) (rt_live RT Σ) -> A mod 8 = 0 ->
  Sg <= S -> S + 112 <= Sg + ng -> S mod 8 = 0 -> (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) ->
  (S + 112 <= A \/ A + 7176 <= S) ->
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 144 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc IA14_IRESET m)))
    (ASTA RT Σ PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms
       /\ rt_after_f RT Σ (bv_unsigned sp) lo m m' /\ wmono asegs m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112); (A, A + 7176)] m m'
       /\ (exists j20, rw_cells asegs m' S (ir14_strm4 ni ai no ao p1 p2 A j20))
       /\ rw_cells asegs m' A (ia14_scalW (wz S) 16180 (wz 0) 6 6 (wz 0) (wz (-1)) (wz 32768) vp36 vchk (wz 0) (wz 0) 15 15
                                 (wz 0) (wz 0) (wz 0) vp84 vwin (wz 0) (wz 0) vlen voff vext (wz (A + 1384)) (wz (A + 1384))
                                 v136 v140 v144 v148 v152 v156 (wz (A + 1384)))
       /\ rw_cells asegs m' (A + 7160) (ia_tail14 (wz 1) (wz (-1)) vwas padT)
       (* the bytes the reset does not write and the cells above leave unnamed: the state's arrays *)
       /\ (forall a : word, A + 168 <= bv_unsigned a < A + 7160 -> m' a = m a))).
End StmtR.

Section IRESETW14.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem inflateReset_proofW14 : inflateReset_cpsW14 RT.
Proof.
  unfold inflateReset_cpsW14.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    S A Sg ng md msgp ni ai ti no ao to p1 p2 jrest padT
    vlast vhd vfl vdm vp36 vchk vtot vhead vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144 v148
    v152 v156 vnext vsane vback vwas lo.
  intros FDO MST -> -> CELLS GA TL MD INA ING A8 G1 G2 S8 SEG SAx ART0 MI0 ST0 LOW LOR SPT SPA. intros T c Hc Hk.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_live_range RT AF Σ m A 7176 ART0 INA) as (A0 & AR & _).
  pose proof (af_live_range RT AF Σ m Sg ng ART0 ING) as (Sg0 & SgR & _).
  unfold RT_STACK, STACK_WIN, USTACK_TOP in *.
  assert (G_LO : lo + 144 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo) by lia.
  assert (RGx : Sg <= S /\ S + 112 <= Sg + ng) by lia.
  assert (RAx : 0 < A /\ A mod 8 = 0 /\ A + 7176 <= lo) by lia.
  assert (BLK : ia14_blk lo S A) by exact (conj (proj1 RAx) (conj (proj1 (proj2 RAx)) (conj (proj2 (proj2 RAx)) SAx))).

  (* inflateReset's entry to __asan_memset *)
  pose proof (ir14_w1W RT AF sp_ lo S Sg ng A md msgp gp (wz TP_A) ni ai ti no ao to p1 p2 jrest
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                vlast vhd vfl vdm vp36 vchk vtot vhead vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144
                v148 v152 v156 vnext F fc m MD G_LO G_LOS G_SPH (proj1 RSx) (proj1 (proj2 RSx)) (proj1 (proj2 (proj2 RSx)))
                (proj2 (proj2 (proj2 RSx))) (proj1 RGx) (proj2 RGx) BLK
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW ING INA CELLS GA) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j & j20 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12
                                                   & -> & MU1 & WM1 & MI1 & ST1 & FRr1 & CELLS1 & GA1) & Hc1').
  clear Hc1.
  assert (EU2 : bv_unsigned (wz (sp_ - 144)) = sp_ - 144) by (apply unsigned_lit; lia).
  assert (WC1 : wclient [(sp_ - 144, sp_); (S, S + 112); (A, A + 168)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (TL1 : rw_cells asegs m1 (A + 7160) (ia_tail14 vsane vback vwas padT)).
  { apply (rw_cells_agree asegs m m1 _ _ TL). apply (agree_iv_of_munch _ m m1 _ _ MU1);
      [lia| unfold ia_tail14; cbn [cells_size csize Nat.add]; lia| unfold ia_tail14; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (WRS1 : wr_at asegs m1 (S + 40) 16).
  { apply (wr_at_sub m1 S 112); [| lia| lia| lia]. apply (rw_cells_wr_at asegs m1 S _ 112 CELLS1). unfold ir14_strm3W, zs_pub.
    cbn [cells_size csize app Nat.add]. lia. }

  (* __asan_memset(&strm->total_out, 0, 16) *)
  eapply (cps_realizes asegs _ _ T c1).
  { apply (MSET Σ PMc (wz IA14_IRESET_RA_MEMSET) (wz (sp_ - 144)) gp (wz TP_A) y1 y2 y3 (wz A) (wz (A + 8)) (wz (S + 40)) (wz 0) (wz 16)
             y4 y5 y6 y7 y8 (wz (A + 16)) (wz (Z.shiftr (A + 8) 3 + SHB)) (wz S) s5 (wz SHB) (wz (Z.shiftr (S + 64) 3 + SHB))
             (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (A + 68) 3 + SHB)) (wz A)
             y9 y10 y11 y12 F fc m1 (S + 40) 16 (Z_to_bv 8 0) lo FDO MST).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - split; [| split].
      + intros _. split.
        * apply (acc_sub asegs m1 Sg ng); [| lia| lia]. exact (proj2 (af_acc_live RT AF Σ m1 Sg ng ART1 ING)).
        * left. exists Sg, ng. split; [exact ING| lia].
      + intros i Hi. rewrite EU2. right; right; left. exists Sg, ng. split; [exact ING| lia].
      + exact WRS1.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU2. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia. }
  { exact Hc1'. }
  clear Hc1'. intros c2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BZ2) & Hc2'). clear Hc2.
  destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
  rewrite EU2 in ST2, PRES2.
  assert (PW2 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ - 144) x /\ ~ (S + 40 <= x < S + 40 + 16)) (bv_unsigned a)
                -> m2 a = m1 a)
    by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
  lazymatch type of FRr1 with rw_cells _ _ ?fa ?fcs => assert (FRr2 : rw_cells asegs m2 fa fcs) end.
  { apply (rw_cells_agree asegs m1 m2 _ _ FRr1). apply (agree_iv_of_pw _ m1 m2 _ _ PW2);
      [lia| unfold ir14_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ir14_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP; lia| lia]. }
  lazymatch type of GA1 with rw_cells _ _ ?ga ?gcs => assert (GA2 : rw_cells asegs m2 ga gcs) end.
  { apply (rw_cells_agree asegs m1 m2 _ _ GA1). apply (agree_iv_of_pw _ m1 m2 _ _ PW2);
      [lia| unfold ia14_scalW; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ia14_scalW in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists A, 7176; split; [exact INA| lia]| lia]. }
  assert (TL2 : rw_cells asegs m2 (A + 7160) (ia_tail14 vsane vback vwas padT)).
  { apply (rw_cells_agree asegs m1 m2 _ _ TL1). apply (agree_iv_of_pw _ m1 m2 _ _ PW2);
      [lia| unfold ia_tail14; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ia_tail14 in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists A, 7176; split; [exact INA| lia]| lia]. }
  assert (CELLS2 : rw_cells asegs m2 S (ir14_strm3 ni ai no ao 0 p1 p2 A j20)).
  { unfold ir14_strm3W, zs_pub in CELLS1. unfold ir14_strm3, zs_pub. cbn [app] in CELLS1 |- *.
    lazymatch type of CELLS1 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
      change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c1; c2; c3; c4; c5; c6; c7] ++ [c8; c9] ++ rest) in CELLS1 end.
    lazymatch goal with |- rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
      change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c1; c2; c3; c4; c5; c6; c7] ++ [c8; c9] ++ rest) end.
    apply rw_cells_app in CELLS1. destruct CELLS1 as [Z1 Z23]. apply rw_cells_app in Z23. destruct Z23 as [_ Z3].
    cbn [cells_size csize Nat.add app] in Z3.
    apply rw_cells_app. split.
    { apply (rw_cells_agree asegs m1 m2 _ _ Z1). apply (agree_iv_of_pw _ m1 m2 _ _ PW2); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists Sg, ng; split; [exact ING| lia]| lia]. }
    apply rw_cells_app. cbn [cells_size csize Nat.add app]. split.
    { apply IA_Bridge.ib14_zeros16; [exact BZ2| exact (wr_at_transport asegs m1 m2 _ _ WRS1 WM2)]. }
    apply (rw_cells_agree asegs m1 m2 _ _ Z3). apply (agree_iv_of_pw _ m1 m2 _ _ PW2); [lia| cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists Sg, ng; split; [exact ING| lia]| lia]. }
  clear FRr1 GA1 TL1 CELLS1 PW2 BZ2.

  (* memset's return to inflateReset's return *)
  rewrite (ret_pc_even IA14_IRESET_RA_MEMSET) in Hc2' by (unfold IA14_IRESET_RA_MEMSET; first [lia | reflexivity]).
  pose proof (ir14_w2W RT AF sp_ lo S Sg ng A md gp (wz TP_A) ni ai no ao p1 p2 j20
                Σ (wz IA14_IRESET_RA_MEMSET) w0 w1 w2 (wz (S + 40)) e1 e2 e3 e4 e5 e6 e7 s5 w3 w4 w5 w6
                j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra vsane vback vwas padT
                vlast vhd vfl vdm vp36 vchk (wz 0) vhead (wz 0) (wz 0) (wz 0) vp84 vwin vhold vbits vlen voff vext vlc vdc
                v136 v140 v144 v148 v152 v156 vnext F2 fc m2
                G_LO G_LOS G_SPH (proj1 RSx) (proj1 (proj2 RSx)) (proj1 (proj2 (proj2 RSx))) (proj2 (proj2 (proj2 RSx)))
                (proj1 RGx) (proj2 RGx) BLK MI2 ART2 LOW ING INA ST2 FRr2 CELLS2 GA2 TL2) as W.
  walk_cps W c2 Hc2' Σ MST. intros c3 Hc3. clear Hc2'.

  apply Hk.
  eapply ASTA_conseq; [exact Hc3|]. intros ms (m3 & RS3 & MU3 & WM3 & MI3 & ST3 & CELLS3 & GA3 & TL3).
  exists m3. split; [rewrite ESP; exact (ia_ret_fc_ret_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RS3)|].
  assert (WC3 : wclient [(sp_ - 144, sp_); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  split; [split; [exact (ART_of_munch RT AF Σ m2 m3 _ lo ART2 LOW MU3 WM3 WC3)| split; [exact MI3| exact ST3]]|].
  split; [exact (wmono_trans asegs m m1 m3 WM1 (wmono_trans asegs m1 m2 m3 WM2 WM3))|].
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (HoS & HoA & _).
    pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
    rewrite (MU3 a) by (cbn [outside]; repeat split; lia).
    rewrite (PRES2 a) by (first [apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia] | lia]).
    apply MU1. cbn [outside]. repeat split; lia. }
  split; [exists j20; exact CELLS3|].
  split; [exact GA3|]. split; [exact TL3|].
  intros a Ha.
  rewrite (MU3 a) by (cbn [outside]; repeat split; lia).
  rewrite (PRES2 a); [| right; right; left; exists A, 7176; split; [exact INA| lia] | lia].
  apply MU1. cbn [outside]. repeat split; lia.
Qed.
End IRESETW14.
