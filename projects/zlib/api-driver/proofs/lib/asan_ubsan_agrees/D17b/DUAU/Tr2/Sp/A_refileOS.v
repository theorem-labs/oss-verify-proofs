(*                      (                            , helper scope (2);            row Sp/A_refileOS,                   ):
                                 = the AU RELABEL of the placed ASan                              (md5         , 0 replay lines),
   by            's                                         (paths and AddrA. qualifiers only); relabel_au         no REVIEW-ZLIB
   (the text walks no code; it is a contract / close lemma over the AU vocabulary). REVIEW-VOCAB ArmStmtA: the build over
                      decides (rc 0, the AU ArmStmtA's statements fit).
   RELABEL DATA CHECK (                   /       ; the     's        class check), every numeric literal of the text:
   - LAYOUT / MODEL values, not image data: 16 (block header), 47 / 64 (2^47, 2^64, the 64-byte granule), 63, 0x1000 (a page),
     2147450880 (the ASan shadow offset, the same on AU), 2048 (fk_fsize_2048's bound), and dsl.c's scratch sizes 8192 / 8208 /
     16384 / 16400 / 32768 / 32784 (the AU ArmStmtA.scratch_okA's own values);
   - IMAGE DATA, each checked against the AU image (AddrAU's symbol sizes, StdioFilesA): RSTDOUT + 232 = the AU __stdout_FILE
     (dz 232); RSTDOUT_BUF + 1024 inside the AU stdout buf (RSTDOUT_BUF = d_stdout__buf + 0x8, dz 1032); d_stdin__buf + 0x20
     inside the AU stdin buf (dz 1032), the AU canonical ACI_BUFH bound; d_fa_n + 0x4 = the end of the 4-byte fa_n (AU dz 32
     with its redzone); d_tramp_armed + 8 .. + 12 = exactly the AU d_tramp_n (4 bytes); d_sc_win + 0x8 = the end of the 8-byte
     sc_win pointer (AU dz 32 with its redzone). All hold on AU as on ASan.
   No other REVIEW line; nothing changed by hand. *)
(*                               (                       ;              row A_refileOS, row A_A10): the r2 ASan text of         D17b/DUA/Sp/A_refileOS.v at D17b/DUA/Tr2/Sp/A_refileOS.v, made by           's                     (no address to relabel) and                    (8 From lines and 5 qualified names re-pointed to D17b/DUA/Tr2/...); every other text word for word. Statement only. *)
(*         (ASan refile_def_out, r2 STATEMENT           , FITTED by                  with one added premise
   `0 <= outp < 2^64`; r2 adds the output range's cells at m' (found pricing the proof);                item 2(b)): RE-FILING A K_DEF SLOT after an in-place library call that ALSO writes dsl.c's output buffer (deflate /
   deflateParams with next_out = sc_out), the ASan twin of                                   Consumers: arm 4 (def_params,
          's A4A) and arm 10 (def_push).
   It is A_refileS.refile_defA_stmt with ONE change, in        's A_refileIPS form:
   - X, the call's write set, is the stream's footprint (A_refileS.strm_XA) plus the output buffer [outp, outp + ocap):
     sc_out's scratch payload (the cell at AddrAU.d_sc_out holds outp; at most 16384 bytes), which MemInvAo's scratch_okA
     takes with any bytes. So unlike U (A_refileO's [O] intervals and the scratch layer at m'), the output's new
     contents are not a premise: the arm reads them off the call's post.
   Everything else is refile_defA_stmt's text: the slot, the frame rule from sp, the post (heap over the same blocks,    ,
   mem_inv, the runtime cells, the stack), srep over the same blocks with the gz header kept, the DEF step to the
   library's n (hnL, ztinv r5), and the conclusion (the opened invariant at the VM's n hn, presFA, dinv, the library at
   hnL). Statement only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.   (* def_hdr_ok, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section RefileOS.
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

  (** the call's write set: the stream's footprint, and the output buffer *)
  Definition strm_XoA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) (outp ocap a : Z) : Prop :=
    A_refileS.strm_XA L pv ds a \/ outp <= a < outp + ocap.

  Definition refile_def_outA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (ds ds' : deflate_state) (hn hnL pv sp outp ocap : Z),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
      (* the slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      (* the output: sc_out's scratch payload, at most its 16384 bytes (r1,          's fit         outp in range, so
         the cell gives it exactly, not modulo 2^64) *)
      rw_cells psegs m AddrAU.d_sc_out [C8 (Z_to_bv 64 outp)] -> 0 <= outp < 2^64 -> 0 <= ocap <= 16384 ->
      (* the call, from sp: its frame rule over the stream's footprint and the output *)
      ac_lo F <= sp -> sp <= ac_sp F ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ strm_XoA (bmapA (d_blocks d) LBL) pv ds outp ocap a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      (* the call's post (an in-place call allocates nothing and keeps the statics); r2: the output range is still
         readable and writable at m', with whatever bytes the call left (the frame rule says nothing inside X, and
         scratch_okA's payload cell [CB 16384 _] needs every byte of it) *)
      (exists jo : list byte, rw_cells psegs m' outp [CB (Z.to_nat ocap) jo]) ->
      AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the stream's new representation: the same blocks, the same gz header, the DEF step to the library's n *)
      srep_defA m' (bmapA (d_blocks d) LBL) HA pv z' ds' -> def_blksA ds' = def_blksA ds ->
      ds_gzhead ds' = ds_gzhead ds ->
      (ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) hnL ds') ->
      MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d slot z' ds' hnL) ps0 LA0 LBL0) hp AI
               glob_shzA F RNG (A_refileS.refile_dA d slot z' ds' hn) s m' c LA LBL errv
      /\ presFA AI F (winVA F) m m' /\ dinv (A_refileS.refile_dA d slot z' ds' hn)
      /\ LIBX m' (A_refileS.refile_dA d slot z' ds' hnL) (pws c) LA LBL HA.
End RefileOS.
