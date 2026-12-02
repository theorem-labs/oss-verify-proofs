(*                               r2 port (ASan pin         ) of 11-15                       (       , md5                                 ) by               (one statement line, the image footprint premise: the 11-15 hex image base and length -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo), the form of      's Tr2 A_deStmt / A_drkStmt) +             ; claim                  (     reclaim). Imports my            and         , A_de2F, ZdEndA1, ZdEndA2, ZdEndA3. *)
(* reloc14 cc0c3526af8a2742b5f784322367b755 *)
(*              (ASan deflate, deflateEnd's kill, part 4,           ): LAYER 1 of the kill, the ASan twin of
   DU/Zd/ZdEndWalk1U.dend_walkU: deflateEnd(strm = pv) on the set-16 dsl ASan image implements ONE
   [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => deflateEnd_m hk ds (mkZCall [] 0 z))] in implMDA form,
   representation-free:
   PRE: the heap over [map to_ablock (LO ++ LBL) ++ FK] with the library's blocks LBL in step with the D-state's table;
   the z_stream inside a block of LO (its state, dsl.c's hooks, opaque); the state's block and its four arrays' blocks
   named by the table (a live stream has all four), the state's strm / status cells and its four array pointers; a
   legal status; the five free traces [AFREE_PC; ra] in the layout's list (the hook tail-calls free with s0 = strm +
   56, below sp, so the unwinder stops at once).
   POST: the five ids leave the table and their blocks the list, the tick is unchanged, strm->state = 0, a0 =
   (status == BUSY ? Z_DATA_ERROR : Z_OK), and every client address of the remaining heap at sp but strm->state is
   kept, with its writability.
   Release path (          ,               ): the post's footprint clause is AFpZone.fpk Lay (the frees below). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AImg AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require F_malloc_free.   (* rw_cells_prefix *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_deStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_deF A_de2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdEndA1 ZdEndA2 ZdEndA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

(* ===================================================================== *)
(** ** Kit                                                                *)
(* ===================================================================== *)
Lemma rw_cells_hdA : forall segs (m : word -> option byte) A c cs, rw_cells segs m A (c :: cs) -> rw_cells segs m A [c].
Proof.
  intros segs m A c cs H. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc.F_malloc_free.rw_cells_prefix segs m A [c] cs H).
Qed.

Lemma d_blocks_sdA : forall (d : DS) X, d_blocks (sd_blocks d X) = X.
Proof. intros [] X. reflexivity. Qed.
Lemma sd_blocks_sdA : forall (d : DS) X Y, sd_blocks (sd_blocks d X) Y = sd_blocks d Y.
Proof. intros [] X Y. reflexivity. Qed.

Lemma lremA_incl : forall b bl LBL x, In x (lremA b bl LBL) -> In x LBL.
Proof.
  intros b. induction bl as [|[b' pq] bl IH]; intros [|blk LBL] x H; cbn in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH LBL x H)].
Qed.

(** the five frees' bookkeeping *)
Lemma bremsA_five : forall i1 i2 i3 i4 i5 (bl : list (N * (aptrA * Z))),
  bremsA [i1; i2; i3; i4; i5] bl
  = blk_remove i5 (blk_remove i4 (blk_remove i3 (blk_remove i2 (blk_remove i1 bl)))).
Proof. intros. cbn [bremsA]. rewrite !LibRepAP.bremA_remove. reflexivity. Qed.

Lemma lremsA_five : forall i1 i2 i3 i4 i5 (bl : list (N * (aptrA * Z))) LBL,
  lremsA [i1; i2; i3; i4; i5] bl LBL
  = lremA i5 (blk_remove i4 (blk_remove i3 (blk_remove i2 (blk_remove i1 bl))))
      (lremA i4 (blk_remove i3 (blk_remove i2 (blk_remove i1 bl)))
         (lremA i3 (blk_remove i2 (blk_remove i1 bl))
            (lremA i2 (blk_remove i1 bl) (lremA i1 bl LBL)))).
Proof. intros. cbn [lremsA]. rewrite !LibRepAP.bremA_remove. reflexivity. Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI).

  (** the z_stream's and the state's zero shadow, from the heap (both blocks listed) *)
  Lemma ade_shzA : forall L RNG st LB (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (bz kS : ablk3) (pv : Z),
    AHEAPa L RNG st LB m -> In (to_ablock bz) LB -> In (to_ablock kS) LB ->
    ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
    ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS ->
    shz0 psegs m pv 112 /\ shz0 psegs m (ab3_addr kS + 32) 128.
  Proof.
    intros L RNG st LB m bz kS pv HA IZ IS Z1 Z2 Z8 S1.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IZ) as (BKz & BNz & BTz & BMz & _ & _ & SBz).
    destruct (ablk3_factsA AI _ _ _ _ _ _ HA IS) as (BKs & BNs & BTs & BMs & _ & _ & SBs).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKz, BKs.
    split.
    - eapply (shz0_of_ablockA m (ab3_addr bz) (ab3_size bz)); [exact SBz| lia| lia| Z.div_mod_to_equations; lia
                                                             | lia| lia| exact Z8| reflexivity| lia].
    - eapply (shz0_of_ablockA m (ab3_addr kS) (ab3_size kS)); [exact SBs| lia| lia| Z.div_mod_to_equations; lia
                                                             | lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia].
  Qed.

  (** the cells deflateEnd reads, carried by a heap call that keeps both blocks *)
  Definition ade_cellsA (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (pv S opq stv P H R W : Z) : Prop :=
    rw_cells psegs m (pv + 56) (ade_strm S A_FA_ZALLOC A_FA_ZFREE opq)
    /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 stv)] /\ rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 P)]
    /\ rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 W)] /\ rw_cells psegs m (S + 112) [C8 (Z_to_bv 64 R)]
    /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 H)].

  Lemma ade_cells_presA : forall LB SP (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) (bz kS : ablk3) pv opq stv P H R W,
    apres LB SP m m' -> In (to_ablock bz) LB -> In (to_ablock kS) LB ->
    0 <= ab3_addr bz -> ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz ->
    0 <= ab3_addr kS -> ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS -> ab3_addr kS + ab3_size kS <= 2 ^ 64 ->
    ab3_addr bz + ab3_size bz <= 2 ^ 64 ->
    ade_cellsA m pv (ab3_addr kS + 32) opq stv P H R W -> ade_cellsA m' pv (ab3_addr kS + 32) opq stv P H R W.
  Proof.
    intros LB SP m m' bz kS pv opq stv Pp Hh Rr Ww KP IZ IS Z0 Z1 Z2 S0 S1 S2 Z3 (C1 & C2 & C3 & C4 & C5 & C6).
    unfold ade_strm in *.
    unfold ab3_addr, ab3_size in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C1| exact IZ| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C2| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C3| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C4| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C5| exact IS| cbn; lia ..].
    - eapply (rw_cells_pres_blkA AI); [exact KP| exact C6| exact IS| cbn; lia ..].
  Qed.

  (** ... and by the frame's stores below the entry sp *)
  Lemma ade_cells_munchA : forall (m m1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem) sp pv S opq stv P H R W,
    munch [(sp - 80, sp)] m m1 -> wmono psegs m m1 -> 0 <= pv -> 0 <= S ->
    pv + 112 <= sp - 80 -> S + 128 <= sp - 80 ->
    ade_cellsA m pv S opq stv P H R W -> ade_cellsA m1 pv S opq stv P H R W.
  Proof.
    intros m m1 sp pv Sx opq stv Pp Hh Rr Ww MU WM P0 S0 PL SL (C1 & C2 & C3 & C4 & C5 & C6).
    unfold ade_strm in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply rw_cells_transport; try eassumption;
      cbn; lia.
  Qed.

  (** the walk *)
  Definition dend_walkA : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (st : PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ds : deflate_state) (z : zstrm) (pv opq : Z)
           (bz kP kH kR kW kS : ablk3) (iP iH iR iW iS : N),
      AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      mem_inv psegs m -> stk psegs m lo sp -> rt_cellsA m ->
      ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      rng RNG lo (al_top Lay - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      Forall (fun r => In [AFREE_PC; r] (al_U Lay)) (ade_ras ++ [A_DE_RA_ST]) ->
      (* the z_stream, inside a block of LO *)
      In bz LO -> ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->
      (* the state's id and its arrays' ids, their blocks *)
      ds_self_blk ds = iS -> ds_pending_buf_blk ds = Some iP -> ds_head_blk ds = Some iH ->
      ds_prev_blk ds = Some iR -> ds_window_blk ds = Some iW ->
      bmapA (d_blocks d) LBL iS = Some kS -> bmapA (d_blocks d) LBL iP = Some kP -> bmapA (d_blocks d) LBL iH = Some kH ->
      bmapA (d_blocks d) LBL iR = Some kR -> bmapA (d_blocks d) LBL iW = Some kW ->
      List.NoDup [iP; iH; iR; iW; iS] -> ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS ->
      (* the cells deflateEnd reads *)
      ade_cellsA m pv (ab3_addr kS + 32) opq (ds_status ds) (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32)
                 (ab3_addr kW + 32) ->
      Deflate.deflateStateCheck ds = false -> drk_status_ok (ds_status ds) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Deflate.deflateEnd_m hk ds (mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\   (* release path *)
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.mem),
             ms' = MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0' t1' t2' s0 s1 (Z_to_bv 64 (ade_ret (ds_status ds)))
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegs)
             /\ fst r = zret0 z (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
             /\ snd r = sd_blocks d (bremsA [iP; iH; iR; iW; iS] (d_blocks d))
             /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) m'
             /\ psa_so st' = psa_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ rt_cellsA m'
             /\ rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)))
        (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 A_DE) fc None m (seg_rom psegs)).
End Walk.
