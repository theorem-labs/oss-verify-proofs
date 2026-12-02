(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMallocE RMalloc_iface RMallocTree RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AllocationScheduleWalk ZliftReplayZA RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Exec MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From Stdlib Require Import Lia.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsS := DPSImg.psegsS.
#[local] Abbreviation PAEF_BLOCK := DPSImg.PAEF_BLOCK.
#[local] Abbreviation PAEF_EXT := DPSImg.PAEF_EXT.

 
Definition tm_sched (m : mem) (bits t : Z) (ext : list Z) : Prop :=
  rw_cells psegsS m PAEF_BLOCK [C1 (Z_to_bv 8 1)]
  /\ rw_cells psegsS m (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 t)]
  /\ rw_cells psegsS m (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength ext))]
  /\ (exists rest : list byte, rw_cells psegsS m PAEF_EXT [CB 4096 (map (Z_to_bv 8) ext ++ rest)])
  /\ 0 <= bits < 2^32 /\ 0 <= t < 2^32 /\ Forall (fun e => 0 <= e < 256) ext.

 
Definition tm_window (sp tp : word) : list (Z * Z) :=
  [(bv_unsigned sp - 16, bv_unsigned sp); (PAEF_BLOCK + 8, PAEF_BLOCK + 12); (errno_addr tp, errno_addr tp + 4)].

Section TrampMallocSite.
  Context {rc : runConstT}.

   
  Definition tramp_malloc_deny_site_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits t : Z) (ext : list Z) (lo : Z) (errv : word)
           (T H C : Type) (l : list zev) (k : unit -> MD PState bptr T H C) (d : dstate bptr T H) (st : PState)
           (Q : C * dstate bptr T H -> PState -> machine_state -> Prop),
      tm_sched m bits t ext -> DslState.aef_bit bits ext t = true ->
      stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> AddrPS.img_hi <= lo ->
      tp = Z_to_bv 64 RMallocRep.RATP -> rw_cells psegsS m (errno_addr tp) [C4 errv] -> mem_inv psegsS m ->
      (forall (m' : mem) (y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         munch (tm_window sp tp) m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
         rw_cells psegsS m' (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (t + 1)))] ->
         rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 12)] ->
         implM psegsS (bindD (replayD raw_malloc raw_free l) k d) st Q
           (MS (mkR ra sp gp tp y0 y1 y2 s0 s1 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10
                    s11 y28 y29 y30 y31)
               F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
      implM psegsS (bindD (replayD raw_malloc raw_free (ZD t :: l)) k d) st Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_tramp_malloc) fc None m (seg_rom psegsS)).

   
  Definition tramp_malloc_grant_site_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits t : Z) (ext : list Z) (n lo B : Z) (errv : word)
           (s : PState) (LB : list MallocBlocks.block)
           (T H C : Type) (b : N) (l : list zev) (k : unit -> MD PState bptr T H C) (d : dstate bptr T H)
           (Q : C * dstate bptr T H -> PState -> machine_state -> Prop),
      tm_sched m bits t ext -> DslState.aef_bit bits ext t = false ->
      RMalloc_iface.RHEAP s LB m -> RMallocTree.rauxv_ok m B -> bv_unsigned sp <= B ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMalloc_iface.RMALLOC_STACK ->
      AddrPS.img_hi <= lo ->
      tp = Z_to_bv 64 RMallocRep.RATP -> rw_cells psegsS m (errno_addr tp) [C4 errv] -> mem_inv psegsS m ->
      a0 = Z_to_bv 64 n -> 0 <= n < 2^32 ->
      (forall (m1 : mem) (p : bptr) (s' : PState) (ms' : machine_state),
         munch (tm_window sp tp) m m1 -> wmono psegsS m m1 ->
         rw_cells psegsS m1 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (t + 1)))] ->
         RMallocE.rmalloc_post_e ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB n lo B m1 errv (Some p) s' ms' ->
         implM psegsS (bindD (replayD raw_malloc raw_free l) k (sd_blocks d ((b, (p, n)) :: d_blocks d))) s' Q ms') ->
      implM psegsS (bindD (replayD raw_malloc raw_free (ZA b n :: l)) k d) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_tramp_malloc) fc None m (seg_rom psegsS)).
End TrampMallocSite.

 
 
 
 
Section TmLiftBind.
  Context {St ptr T H : Type} (segs : list Segment).
  Lemma tm_implMD_liftP_bind : forall {A B} (m : Monad.M St A) (f : A -> MD St ptr T H B) (d : dstate ptr T H) s Q ms,
    implM segs m s (fun a s' ms' => implM segs (f a d) s' Q ms') ms ->
    implM segs (bindD (liftP m) f d) s Q ms.
  Proof.
    intros A B m f d s Q ms H0. unfold bindD, liftP.
    refine (implM_bind segs _ _ s (fun p s' ms' => implM segs (f (fst p) (snd p)) s' Q ms') Q ms _ _).
    - refine (implM_bind segs _ _ s (fun a s' ms' => implM segs (f a d) s' Q ms') _ ms H0 _).
      intros a s' ms' Ha. apply implM_ret. apply evt_done. exact Ha.
    - intros p s' ms' Hp. exact Hp.
  Qed.
End TmLiftBind.

Section TrampMallocSiteProofs.
  Context {rc : runConstT}.
   
  Hypothesis HMALLOC : @RMallocE.rmalloc_stmt_e rc.

  Lemma tramp_malloc_deny_site : tramp_malloc_deny_site_stmt.
  Proof using.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m bits t ext lo errv T H C l k d st Q TS AB ST LO LOI HTP ERR MI K.
    destruct TS as (AR & NC & EL & (rest & EXT) & HB & HT & HE).
    apply ZliftReplayZA.zliftS_replay_ZD.
    refine (implM_evt psegsS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply evt_cut.
    { exact (AllocationScheduleWalk.aef_malloc_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m bits t ext rest lo errv AR NC EL EXT HB HT HE ST LO LOI HTP ERR MI). }
    intros ms1 (y0 & y1 & y2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & y3 & y4 & y5 & y6 & m' & MU & WM & MI' & ST' & NC' & BR).
    rewrite AB in BR. destruct BR as [-> ERR'].
    apply evt_done. exact (K m' y0 y1 y2 z1 z2 z3 z4 z5 z6 z7 y3 y4 y5 y6 MU WM MI' ST' NC' ERR').
  Qed.

  Lemma tramp_malloc_grant_site : @tramp_malloc_grant_site_stmt rc.
  Proof using HMALLOC.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m bits t ext n lo B errv s LB T H C b l k d Q TS AB HR AUX SPB ST AT LO LOI HTP ERR MI Ha0 HN K.
    destruct TS as (AR & NC & EL & (rest & EXT) & HB & HT & HE).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold RMalloc_iface.RMALLOC_STACK in LO.
    apply ZliftReplayZA.zliftS_replay_ZA.
    apply tm_implMD_liftP_bind.
    refine (implM_evt psegsS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply evt_cut.
    { exact (AllocationScheduleWalk.aef_malloc_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m bits t ext rest lo errv AR NC EL EXT HB HT HE ST
               ltac:(unfold AllocationScheduleWalk.AEF_MALLOC_DEPTH; clear - LO; lia) LOI HTP ERR MI). }
    intros ms1 (y0 & y1 & y2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & y3 & y4 & y5 & y6 & m1 & MU & WM & MI1 & ST1 & NC1 & BR).
    rewrite AB in BR. destruct BR as [-> ERR1].
    apply evt_done. subst tp.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2^64) in RSP.
     
    assert (HR1 : RMalloc_iface.RHEAP s LB m1).
    { apply (RMalloc_ifaceP.RHEAP_frame_proof s LB m m1 (tm_window sp (Z_to_bv 64 RMallocRep.RATP)) HR MU WM).
      unfold tm_window. constructor; [left; cbn [fst snd]; clear - LO AT; lia|].
      constructor.
      - right; left. cbn [fst snd]. unfold DPSImg.PAEF_BLOCK.
        unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
      - constructor; [| constructor].
        right; left. cbn [fst snd].
        unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP.
        unfold RMallocRep.RATP. rewrite unsigned_lit by lia. lia. }
    assert (AUX1 : RMallocTree.rauxv_ok m1 B).
    { apply (RMallocTree.rauxv_ok_frame m m1 B (tm_window sp (Z_to_bv 64 RMallocRep.RATP)) AUX MU WM).
      unfold tm_window. constructor; [cbn [fst snd]; split; [clear - SPB; lia| right; unfold DPSImg.RAUXV_CELL; lia]|].
      constructor; [cbn [fst snd]; unfold DPSImg.PAEF_BLOCK, DPSImg.RAUXV_CELL; split; lia|].
      constructor; [| constructor].
      cbn [fst snd]. unfold RMallocRep.RATP, DPSImg.RAUXV_CELL. rewrite unsigned_lit by lia. split; lia. }
    eapply implM_mono.
    { apply (HMALLOC ra sp gp (Z_to_bv 64 RMallocRep.RATP) y0 y1 y2 s0 s1 a0 z1 z2 z3 z4 z5 z6 z7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 y3 y4 y5 y6 F fc m1 s LB n lo B errv HR1 AUX1 SPB ST1 AT); [unfold RMalloc_iface.RMALLOC_STACK; lia| exact ERR1| exact MI1| reflexivity| exact Ha0| exact HN]. }
    intros [p|] s' ms' Hpost; cbv beta.
    - apply ZliftReplayZA.zliftS_replay_ZA_grant. exact (K m1 p s' ms' MU WM NC1 Hpost).
    - cbv iota. apply ZcLift.implMD_unr_bind.
  Qed.
End TrampMallocSiteProofs.
