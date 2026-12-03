(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* RETARGET r1 (                    ,                     ,            's YES       ;                 ):                found
   NO literal of the old image in this text (its .rt output was byte-identical); namecheck: no AddrAU name used; decscan: no
   decimal in the image ranges; hexdec count: no hex constant of the source turned decimal; addr-audit v3 OK. The text is
   the 11-15 statement with module paths renamed only: nothing differs, nothing is stronger. *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                    (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg | shared:ModelA | Both:RTlsA ShadowA); body whole paths to twinned texts given `Both.`: AsanW.AMalloc_iface 4, D6A.RtCellsA 1. *)
(*         (ASan refile_def, SHARED-SITES row "refile_def (ASan)"; r0 STATEMENT           , for          's fit before
   the proof): RE-FILING A K_DEF SLOT after an in-place library call (deflateReset / ResetKeep / Prime / Tune / SetHeader
   / SetDictionary / Params / deflate: the form (i) whole calls of ZdStmtA, whose writes lie in the slot's own stream),
   the ASan twin of                              Consumers: arms 4, 5, 6, 8, 9, 10 (and 13).
   From the opened invariant before the call (MemInvAo at librepA, the slot's header map HA named), the call's frame rule
   and post, and the stream's new representation (z', ds') with the same blocks, it gives the opened invariant after
   the call at the slot's new entry, the library at the n the arm files after the call (hnL; ztinv r5's DEF step), the
   arm-level preservation and dinv.
   What differs from U:
   - the call's write set is given in A_pendGA's frame-rule form: every client address of the heap interface at the
     call's sp but the stream's footprint X (its z_stream and its blocks, LibRepA's fp_strmA / fp_blksA) is kept, with
     its writability; an in-place call's post (ZdStmtA.zd_retA: munch over strm_ivlsA ++ the stack) gives it;
   - the call's post supplies the ASan heap (AHEAP over the same block list: an in-place call allocates nothing),
              , mem_inv, the runtime cells and the stack below sp, as A_pendGA.minvc_close_callA takes them;
   - the conclusion is the OPENED invariant (LA LBL errv kept), the form A_pendGA and the create tails chain;
   - the representation is LibRepA's (Section variables, as A_hputLS); the arms run at the concrete one
     (LibRepFullA).
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.   (* def_hdr_ok, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section RefileS.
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

  (** the stream's footprint, what an in-place call on the slot may write: its z_stream and its blocks *)
  Definition strm_XA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) (a : Z) : Prop :=
    fp_strmA pv a \/ fp_blksA L (def_blksA ds) a.

  (** the slot's new entry, as the VM records it (n unchanged) and as the library files it (hnL) *)
  Definition refile_dA (d : DS) (slot : N) (z' : zstrm) (ds' : deflate_state) (n : Z) : DS :=
    sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := n |}).

  Definition refile_defA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (ds ds' : deflate_state) (hn hnL pv sp : Z),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
      (* the slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      (* the call, from sp: its frame rule over the stream's footprint *)
      ac_lo F <= sp -> sp <= ac_sp F ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ strm_XA (bmapA (d_blocks d) LBL) pv ds a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      (* the call's post (an in-place call allocates nothing and keeps the statics) *)
      AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the stream's new representation: the same blocks, the same gz header, the DEF step to the library's n *)
      srep_defA m' (bmapA (d_blocks d) LBL) HA pv z' ds' -> def_blksA ds' = def_blksA ds ->
      (* zlib 1.4 (      ,           ): "or cleared" (1.4's deflateResetKeep stores gzhead := Z_NULL), as U's
         A_refile.refile_def_n and P's PA_refile.refile_defP_n; a call that keeps it passes or_introl *)
      (ds_gzhead ds' = ds_gzhead ds \/ ds_gzhead ds' = 0) ->
      (ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) hnL ds') ->
      MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (refile_dA d slot z' ds' hnL) ps0 LA0 LBL0) hp AI glob_shzA
               F RNG (refile_dA d slot z' ds' hn) s m' c LA LBL errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_dA d slot z' ds' hn)
      /\ LIBX m' (refile_dA d slot z' ds' hnL) (pws c) LA LBL HA.
End RefileS.
