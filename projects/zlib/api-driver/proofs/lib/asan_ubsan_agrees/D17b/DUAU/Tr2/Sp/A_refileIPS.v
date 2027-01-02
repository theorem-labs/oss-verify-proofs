(*                      (                         ;            's        C       ): the AU RELABEL of          's GREEN ASan r2
   text                               (placed in      ) to                                by            's                    
   (                RELABEL RULE): 21 path rewrites, 1 AddrA. qualifier; no statement or proof line changed. REVIEW lines:
   one REVIEW-VOCAB (l.48, ArmStmtA): the text names only AU-vocabulary terms that the AU ArmStmtA r5 / A_minvA define
   (actx_siteA, MemInvAo, LBa, pws, presFA, winVA, ac_lo / ac_sp / ac_L) and builds over them (round ip-2 rc 0 over      
   alone after l0bn); it walks nothing. hput_syncA's ONE HOME on AU (   ): the AU site sites/au/inflate_push_siteA_r2 cites
   it (                  ). The           header below is the ASan text's. Statement only. *)
(*                      (                        ;    ): the r2 text D17b/DUA/Tr2/Sp/A_refileIPS.v =        
   D17b/DUA/Sp/A_refileIPS.v (replay-free) through           's recipe (relabel_a1: nothing to map; repath_a1: 14 From
   lines, 8 qualified names to the D17b/DUA/Tr2 paths); no statement line changed. Built over       plus     copies of the
   published, not yet placed ZtRepA, ZtLawsA, ZtSyncA,              ,             ,                   PROVISIONAL. *)
(*         (ASan refile_inf for inflate(), r0 STATEMENT           , for arm 20 [inf_push];                  item 3:
   "state inflate()'s re-file separately, with the output range and the header record in its X and the scratch update
   in its d'"): [refile_infPA_stmt], RE-FILING the K_INF slot after inflate(), in the form of        's A_refileIS (G)
   [refile_infGA_stmt] with three changes:
   - X is A_infwStmt.infXA, the call's own write set (fitted       ): (G)'s stream footprint and hook cells, plus the
     output buffer [outp, outp + ocap) and, when the state names a header, the record's ranges (A_infwStmt.hfpA);
   - the output buffer is sc_out's (dsl.c passes next_out = sc_out, at most 16384 bytes, MemInvAo's scratch_okA block),
     so scratch_okA's arbitrary bytes there are what the call changes;
   - the arm's model puts the record back (ZArmsGen.hd_put_sync (is_head st) hd') before the slot's hstore, so the new
     D-state is [refile_iA (hput_syncA d' (is_head st) hd') ..]; the premises give the record as inflate leaves it
     (A_infwStmt.hrepA at m', and r1's ZtSyncA.bufs_keptA: each buffer kept at its length or cleared, the caps
     unchanged, ZiHdKept), which is what        's ZtSyncA.TREP_HEAD_PUT_SYNC_A (proved in ZtSyncPfA) takes.
   Everything else is (G)'s text: the grants nb / NL, the counter, the heap,    , the stack, srep over the grown map,
   the permutation of the stream's blocks; CAR and the head id come from A_infwStmt's post (CAR ist', is_head ist' =
   is_head ist). Statement only.
   r1 (          ,                /                 ): the record's premise takes ZtSyncA.bufs_keptA (U's bufs_kept:
   inflate may CLEAR a buffer the gzip header lacks) in place of ZtLawsA.same_bufsA, as A_infwStmt r5's post does; and
            's two refileOS lines (       /       ): `0 <= outp < 2^64`, and the output range's cells at m' (scratch_okA
   at m' needs the whole sc_out payload). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateCarDef GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsA ZtSyncA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileIS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** the D-state after ZArmsGen.hd_put_sync id h: nothing for id = 0; else the record put at id and the driver's view of
    its buffers re-synchronised (a model step) *)
Definition hput_syncA (d : DS) (id : Z) (h : gz_header) : DS :=
  if id =? 0 then d
  else let t1 := zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h) in
       sd_t d (zt_set_ibufs t1 (ib_update (zt_ibufs t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) h))).

Section RefileIPS.
  Context {rc : runConstT}.
  (** M2's representations (LibRepA's Section variables) *)
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** (P) inflate(): (G)'s grants; X = inflate's write set; the record put back by the arm *)
  Definition refile_infPA_stmt : Prop :=
    forall (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hd hd' : gz_header) (hn pv sp outp ocap hpp : Z)
           (nb : list (N * (aptrA * Z))),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
      (* the slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      (* the output: sc_out's scratch payload, at most its 16384 bytes *)
      rw_cells psegs m AddrAU.d_sc_out [C8 (Z_to_bv 64 outp)] -> 0 <= outp < 2^64 -> 0 <= ocap <= 16384 ->
      (* the header the state's head id names, and its record in the table *)
      A_infwStmt.head_atA HA st hpp -> hd = hd_lookup (zt_heads (d_t d)) (is_head st) ->
      (* the call, from sp: its frame rule over inflate's write set *)
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ A_infwStmt.infXA (bmapA (d_blocks d) LBL) HA pv st outp ocap hpp hd' a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      (* the call's post: the grants ((G)'s text) *)
      d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ->
      d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 ->
      d_alloc_n d' < 2^31 ->
      (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') -> List.NoDup (map fst nb) ->
      lbl_relA nb NL ->
      (* r1: the output range, readable and writable at m' with whatever bytes the call left *)
      (exists jo : list byte, rw_cells psegs m' outp [CB (Z.to_nat ocap) jo]) ->
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the stream's new representation over the grown block map; CAR; the head id kept *)
      srep_infA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv z' st' ->
      Permutation (map fst nb ++ inf_blksA st) (inf_blksA st') ->
      LibRepA.CARS st' -> is_head st' = is_head st ->
      (* the record as inflate leaves it: at its ranges, its buffers' lengths kept *)
      (hpp <> 0 -> A_infwStmt.hrepA m' HA (is_head st) hd' /\ ZtSyncA.bufs_keptA hd hd') ->
      MemInvAo LIB hp AI glob_shzA F RNG'
        (A_refileIS.refile_iA (hput_syncA d' (is_head st) hd') slot z' st' hn) s' m' c LA (NL ++ LBL) errv
      /\ presFA AI F (winVA F) m m'
      /\ dinv (A_refileIS.refile_iA (hput_syncA d' (is_head st) hd') slot z' st' hn)
      /\ LIBX m' (A_refileIS.refile_iA (hput_syncA d' (is_head st) hd') slot z' st' hn) (pws c) LA (NL ++ LBL) HA.
End RefileIPS.
