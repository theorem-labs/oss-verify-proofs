(*               (              ,             ),             the r2 twin of the 11-15 ASan                      (       ,
   replay-free;                no address rows), re-pathed by           's              to the r2 vocabulary (D17b/DUA/Tr2,
   AsanW, D6A, ArmStmtA), LibRepA to its r2 kit path D17b/DUA/Tr2/Sp and A_hookStmt to D17b/DUA/Tr2/Zi (      's target
   paths). Statement only, 11-15 names kept (copyX, copy_postA, copy_call_stmtA); nothing else changed.
   Original header follows. *)
(*         (ASan copy arms 12 / 23, r0 STATEMENT           , for          's fit;           "compose 23 with them as Section
   hypotheses"): THE COPY CALL'S CONTRACT in one shape, generic in the copied state's type, the ASan twin of        's
   DU/Sp/A_copyT.copy_call_stmt. deflateCopy(dest, source) and inflateCopy(dest, source) on the set-16 dsl ASan image
   each imply it by a short bridge (U's deflateCopy_call_ok / inflateCopy_call_ok), so the copy tail (copy_tail_genA,
          's next) closes both arms' tails from this one text. The form is pc-inflate's inflateInit2_stmtA's (form (i),
                   ), with what differs:
   - the model: [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => cpy hk s) d] (op_def_copy / op_inf_copy);
   - a0 = the destination pd (dsl_zalloc's block payload, r2: any 112 bytes), a1 = the source's word pv;
   - the             representation srepS at the current block map (U's form), its z_stream inside a client block; the
     destination apart from the source's stream and from the source's blocks' footprint;
   - the allocation count bound [tk], the entry [ent], the stack [STK] and the unwinder's extra traces [TRS] (the copy's
     zfree path on a failed allocation) are the instance's;
   - the frame rule: every client address at the caller's sp but the destination's 112 bytes and the hook's two counters
     is kept (A_i2wStmt's i2wX with pd);
   - the result: on Z_OK the copy's representation srepS over the grown block map at the destination with the SAME
     zstrm, the grants a permutation of its blocks, and keepS (what a copy keeps of the source); otherwise no grant.
   This is the post that A_hputLS.PEND_INTRO_A takes (srep_ofA at ZO_def / ZO_inf z dd).
   r1 (                 fit, its suggestion): both z_streams lie in a block of LB (the caller's arena), as A_d2wStmt's do.
   r2 (              ): the destination's 112 bytes are ANY bytes ([CB 112 pdj], U's copy_call_stmt form), not
   A_i2wStmt.fresh_zstreamA: dsl.c's copy arms take d from dsl_zalloc directly (zeroed, no hooks installed), and
   deflateCopy / inflateCopy overwrite d with the source's z_stream before they read it. The z_stream size is written
   112 (A_i2wStmt.ZSTRM_SIZE_A), so the file no longer imports A_i2wStmt and lays on its own.
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** what a copy call may write among the caller's client addresses: the destination z_stream, the hook's two counters *)
Definition copyX (pd a : Z) : Prop := LibRepA.fp_strmA pd a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a.

Section CopyCS.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** the post; [r] = ((the copy or None, the call's result), d'). Back at ra with a0 = rc and every callee-saved register
      kept; the D-state: the grants prepended to the table, the counter advanced by at most tk; the heap: the grants'
      blocks NL joined; the stack and its window's zero shadow; the frame rule; the result *)
  Definition copy_postA {S : Type} (srepS : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> S -> Prop)
      (blksS : S -> list N) (keepS : S -> S -> Prop) (tk STK : Z)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z) (lo pd : Z) (z : zstrm)
      (st : S) (m : mem)
      (r : (option S * Z) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(od, rcv) := res in
    (*         (the release path): a failing copy frees, so the footprint is kept apart from the zone (AFpZone.fpk) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      (* the D-state *)
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + tk
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      (* the heap *)
      /\ LibRepA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) STK
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ copyX pd a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ -2^31 <= rcv < 2^31
      /\ match od with
         | Some dd => rcv = Z_OK /\ Permutation (map fst nb) (blksS dd)
                      /\ srepS m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pd z dd /\ keepS st dd
         | None => rcv <> Z_OK /\ nb = [] /\ NL = []
         end.

  (** cpy(dest = pd, source = pv), the source's state st over zstrm z. THE MODEL is
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => cpy hk st) d] (ZArmsGen.op_def_copy / op_inf_copy) *)
  Definition copy_call_stmtA {S : Type} (srepS : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> S -> Prop)
      (blksS : S -> list N) (keepS : S -> S -> Prop)
      (cpy : zhooks zghost -> S -> ZIface.SM zghost (option S * Z)) (tk ent STK : Z) (TRS : list (list Z)) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv pd : Z) (z : zstrm) (st : S) (pdj : list byte),
      (* the heap,          's statics, the D-state the hooks read and bump *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + tk < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the machine, the stack *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + STK <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) STK ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the unwinder's traces: the hook's malloc, malloc's own, and the instance's (its zfree path) *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      Forall (fun t => In t (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) TRS ->
      (* the             representation, its z_stream inside a client block *)
      srepS m (LibRepA.bmapA (d_blocks d) LBL) HA pv z st -> 0 < pv ->
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      (* the destination: 112 bytes of a client block (dsl_zalloc's) in a client window apart from the stack, zero
         shadow; apart from the source's stream and the source's blocks *)
      rw_cells psegs m pd [CB 112 pdj] -> pd mod 8 = 0 -> 0 < pd -> shz0 psegs m pd 112 ->
      amem_rng pd 112 -> AddrA.img_hi <= pd -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
      (exists b, In b LB /\ ab3_addr b <= pd /\ pd + 112 <= ab3_addr b + ab3_size b) ->
      (forall a, pd <= a < pd + 112 ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (blksS st) a) ->
      (* the footprint: the stack to the run's top, the image, the two z_streams, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
      rng RNG pd 112 -> rng RNG (shadow_of pd) (Z.of_nat (nshz pd 112)) ->
      rng RNG pv 112 -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112)) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => cpy hk st) d) s
        (copy_postA srepS blksS keepS tk STK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pd z
           st m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pd) (wz pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz ent) fc None m (seg_rom psegs)).
End CopyCS.
