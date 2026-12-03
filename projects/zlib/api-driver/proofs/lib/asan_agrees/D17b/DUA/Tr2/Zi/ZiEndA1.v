(* reloc14 b34a759435889969245f4cc5d982c451 *)
(* pc-inflate (ASan inflate, inflateEnd's kill, part 1,           ): LAYER 1 of the kill, the ASan twin of
   DU/Zi/ZiEndWalkU.end_walkU, in             's form for deflateEnd (DUA/Zd/ZdEndA4.dend_walkA): inflateEnd(strm = pv)
   on the set-16 dsl ASan image implements ONE [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => inflateEnd_m hk ist
   (mkZCall [] 0 z))] in implMDA form, representation-free.
   PRE: the heap over [map to_ablock (LO ++ LBL) ++ FK] with the library's blocks LBL in step with the D-state's table;
   the z_stream inside a block of LO (its state, dsl.c's hooks, opaque); the state's block, and the window's when the
   state has one, named by the table; the state's strm / mode cells and its window pointer; a legal state; the two free
   traces [AFREE_PC; ra] in the layout's list (the hook tail-calls free with s0 = strm + 56, below sp, so the unwinder
   stops at once).
   POST: the freed ids (ie_freesA: the window's, then the state's) leave the table and their blocks the list, the tick is
   unchanged, strm->state = 0, a0 = Z_OK, and every client address of the remaining heap at sp but strm->state is kept,
   with its writability. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_iendStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** The model                                                          *)
(* ===================================================================== *)
(** the ids inflateEnd frees, in issue order (the replay's): the window's, then the state's *)
Definition ie_freesA (st : inflate_state) : list N := oblkA (is_window_blk st) ++ [is_self_blk st].

(** inflateEnd on a legal state: the frees (newest first) and Z_OK; the tick untouched *)
Lemma inflateEnd_runA : forall (req garb : Z -> Z -> Z) st zc (g : zghost), Inflate.inflateStateCheck st = false ->
  Inflate.inflateEnd_m (hooksD req garb) st zc g
  = Prog.MRet (zret0 (zc_strm zc) Z_OK, mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZLogFacts.iend_frees st ++ zg_log g)).
Proof.
  intros req garb st zc g C. unfold Inflate.inflateEnd_m. rewrite C.
  unfold ZLogFacts.iend_frees, ZLogFacts.ofree. destruct (is_window_blk st); reflexivity.
Qed.

Lemma rev_iend_freesA : forall st, rev (ZLogFacts.iend_frees st) = map ZF (ie_freesA st).
Proof.
  intros st. unfold ZLogFacts.iend_frees, ie_freesA, ZLogFacts.ofree, oblkA. destruct (is_window_blk st); reflexivity.
Qed.

(* ===================================================================== *)
(** ** The walk's statement                                               *)
(* ===================================================================== *)
Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  Definition iend_walkA : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (st : PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ist : inflate_state) (z : zstrm) (pv opq mode W : Z)
           (bz kS : ablk3),
      AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      mem_inv psegs m -> stk psegs m lo sp -> rt_cellsA m ->
      ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      rng RNG lo (al_top Lay - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      In [AFREE_PC; A_IE_RA_W] (al_U Lay) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
      (* the z_stream, inside a block of LO *)
      In bz LO -> ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->
      (* the state's block, the window's when there is one (two ids) *)
      bmapA (d_blocks d) LBL (is_self_blk ist) = Some kS -> ab3_addr kS + 32 + 96 <= ab3_addr kS + ab3_size kS ->   (* zlib 1.4: the window pointer is at S + 88 (1.3.1: S + 72), so the walk reads the state's first 96 bytes *)
      match is_window_blk ist with
      | Some iW => exists kW, bmapA (d_blocks d) LBL iW = Some kW /\ W = ab3_addr kW + 32 /\ iW <> is_self_blk ist
      | None => W = 0
      end ->
      (* the cells inflateEnd reads *)
      rw_cells psegs m (pv + 56) (aie_strm (ab3_addr kS + 32) AddrA.f_fa_zalloc_hook AddrA.f_fa_zfree_hook opq) ->
      rw_cells psegs m (ab3_addr kS + 32) [C8 (wz pv); C4 (wz mode)] ->
      rw_cells psegs m (ab3_addr kS + 32 + 88) [C8 (wz W)] ->
      IE_HEAD <= mode <= IE_SYNC -> Inflate.inflateStateCheck ist = false ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Inflate.inflateEnd_m hk ist (mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\   (* release path *)
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
             ms' = MS (mkR ra (wz sp) gp (wz RATP_A) t0' t1' t2' s0 s1 (wz Z_OK)
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegs)
             /\ fst r = zret0 z Z_OK
             /\ snd r = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
             /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
             /\ psa_so st' = psa_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ rt_cellsA m'
             /\ rw_cells psegs m' (pv + 56) [C8 (wz 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)))
        (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_IE) fc None m (seg_rom psegs)).
End Walk.
