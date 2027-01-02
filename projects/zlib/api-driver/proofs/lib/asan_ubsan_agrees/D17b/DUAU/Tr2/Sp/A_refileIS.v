(*                      (                     ,            's YES       ;               row 163): r2 AU kit
   D17b/DUAU/Tr2/Sp/A_refileIS.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS: the 11-15       Both
   DUA/Sp/A_refileIS.v (strm_XIA, refile_iA, refile_inf{S,G,F,H}A_stmt, hdone_XA), whole file, the 11-15 names and
   statements, by            's                  (TOOLS a6ae4f0b: port_r4 +             + retarget_r5; no image literal,
   namecheck / decscan / hexdec clean). No statement changed. Cross-check (no import):          's ASan r2 A_refileIS 2bf97d65
   has the same code lines after the tree prefixes are normalised (only the Require line layout differs). *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                     (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg | shared:ModelA | Both:RTlsA ShadowA); body whole paths to twinned texts given `Both.`: AsanW.AFpZone 2, AsanW.AMalloc_iface 7, D6A.RtCellsA 4, DUA.Zi.A_hookStmt 1. *)
(*         (ASan refile_inf, r0 STATEMENTS           , for          's fit before the proofs): RE-FILING A K_INF SLOT
   after an in-place inflate-family call, the K_INF twins of        's A_refileS.refile_defA_stmt (the DEF case, same
   blocks). Consumers: arm 15 (inflateReset / ResetKeep: [refile_infSA_stmt]; inflateReset2: [refile_infFA_stmt]),
   arm 16 (inflateSetDictionary: [refile_infGA_stmt]), arm 13 (inflate(): [refile_infGA_stmt]).
   Each takes the opened invariant before the call (MemInvAo at librepA, the slot's header map HA named), the call's
   frame rule over the stream's footprint X and its post, and the stream's new representation, and gives the opened
   invariant after the call at the slot's new entry, the library there, the arm-level preservation and dinv.
   What differs from refile_defA_stmt:
   - the slot's object is ZO_inf; its n (the header id the VM records) is unchanged by these calls, so the VM's and the
     library's entries coincide (no hnL);
   - the slot condition (LibRepA.zt_slot_okA at ZO_inf: the header id and InflateCarDef.CAR) is carried by two premises
     the calls' posts give (A_irwStmt's r1 posts): CAR kept, and the header id kept or cleared;
   - (G) the call may grant blocks (the window): the D-state's table gains nb, the counter moves at most once, the heap's
     list gains NL (A_irwStmt.isdw_postA's form), and X includes the zalloc hook's two cells;
   - (F) the call may free the window (A_irwStmt.ir2w_postA's form: LibRepA.bremsA / lremsA over A_irwStmt.ir2_frA).
   Statements only.
   r1 (              , found by the proof of (G)): (G) takes the tick counter's room `d_alloc_n d' < 2^31`; dinv of the
   new D-state needs it (vm_wf), and r0's premises allowed d_alloc_n d = 2^31 - 1 with the counter moved.
   r2 (                 /              ,                /       ,                  item 5): (H) [refile_infHA_stmt] for
   inflateGetHeader (arm 18; arm 13 may use it), (S)'s text with two changes:
   - the slot condition at the table as ONE premise, `zt_slot_okA (d_t d) (A_hsiteS.hput_eA K_INF (ZO_inf z' st') hn)`
     (written out as the record, so the file needs no A_hsiteS), in place of (S)'s CAR and header-id premises (the call files a NEW header id; the arm files it in the table before
     the call, by ZtLawsA's new-header and ibuf laws, and proves the premise from the model);
   - the frame also lets the call write the header's done field [hpd + 72, hpd + 76) ([hdone_XA]), which it writes
     with the value it had (dsl.c's header is built with done = 0, and inflateGetHeader stores 0), so the table's
     record is unchanged: `rw_cells m (hpd + 72) [C4 dn]` and `rw_cells m' (hpd + 72) [C4 dn]`.
   r3 (                 , found by the proof of (H)): (H) also takes `AddrAU.img_hi <= hpd`, the header above the
   image. The done field written back with its old value then leaves the raw memory unchanged (the image's
   writable segments could otherwise answer a read of an unset byte, so m' and m could differ there with equal
   reads). The arm passes it from the header's block (hpd = A + 16, A above the image). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateCarDef.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section RefileIS.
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
  Definition strm_XIA (L : N -> option ablk3) (pv : Z) (st : inflate_state) (a : Z) : Prop :=
    fp_strmA pv a \/ fp_blksA L (inf_blksA st) a.

  (** the slot's new entry (n unchanged) *)
  Definition refile_iA (d : DS) (slot : N) (z' : zstrm) (st' : inflate_state) (n : Z) : DS :=
    sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := n |}).

  (** (S) THE SAME BLOCKS (inflateReset / inflateResetKeep): no allocation, the heap's list unchanged *)
  Definition refile_infSA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hn pv sp : Z),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
      (* the slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      (* the call, from sp: its frame rule over the stream's footprint *)
      ac_lo F <= sp -> sp <= ac_sp F ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      (* the call's post (an in-place call allocates nothing and keeps the statics) *)
      AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the stream's new representation: the same blocks; CAR kept; the header id kept or cleared *)
      srep_infA m' (bmapA (d_blocks d) LBL) HA pv z' st' -> inf_blksA st' = inf_blksA st ->
      (LibRepA.CARS st -> LibRepA.CARS st') -> (is_head st' = 0 \/ is_head st' = is_head st) ->
      MemInvAo LIB hp AI glob_shzA F RNG (refile_iA d slot z' st' hn) s m' c LA LBL errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_iA d slot z' st' hn)
      /\ LIBX m' (refile_iA d slot z' st' hn) (pws c) LA LBL HA.

  (** (G) BLOCKS GRANTED (inflateSetDictionary, inflate(): the window): the table gains nb (fresh ids, the counter moved
      at most once), the heap's list gains NL; X adds the zalloc hook's two cells (A_irwStmt.isdX) *)
  Definition refile_infGA_stmt : Prop :=
    forall (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hn pv sp : Z) (nb : list (N * (aptrA * Z))),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
      (* the slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      (* the call, from sp: its frame rule over the stream's footprint and the hook's cells *)
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ (strm_XIA (bmapA (d_blocks d) LBL) pv st a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      (* the call's post: the grants *)
      d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ->
      d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 ->
      d_alloc_n d' < 2^31 ->
      (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') -> List.NoDup (map fst nb) ->
      lbl_relA nb NL ->
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the stream's new representation over the grown block map; CAR kept; the header id kept or cleared *)
      srep_infA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv z' st' ->
      Permutation (map fst nb ++ inf_blksA st) (inf_blksA st') ->
      (LibRepA.CARS st -> LibRepA.CARS st') -> (is_head st' = 0 \/ is_head st' = is_head st) ->
      MemInvAo LIB hp AI glob_shzA F RNG' (refile_iA d' slot z' st' hn) s' m' c LA (NL ++ LBL) errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_iA d' slot z' st' hn)
      /\ LIBX m' (refile_iA d' slot z' st' hn) (pws c) LA (NL ++ LBL) HA.

  (** (F) A BLOCK FREED (inflateReset2: the window, A_irwStmt.ir2_frA): the table and the heap's list lose the freed
      ids' blocks (LibRepA.bremsA / lremsA) *)
  Definition refile_infFA_stmt : Prop :=
    forall (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hn pv sp : Z) (fr : list N),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
      (* the slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      (* the call, from sp: its frame rule over the stream's footprint *)
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
           (LBa F LA (lremsA fr (d_blocks d) LBL)) sp a ->
         ~ strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      (* the call's post: the freed ids are the stream's *)
      incl fr (inf_blksA st) ->
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (lremsA fr (d_blocks d) LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_blocks d (bremsA fr (d_blocks d))) ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the stream's new representation over the shrunk block map; CAR kept; the header id kept or cleared *)
      srep_infA m' (bmapA (bremsA fr (d_blocks d)) (lremsA fr (d_blocks d) LBL)) HA pv z' st' ->
      Permutation (inf_blksA st) (fr ++ inf_blksA st') ->
      (LibRepA.CARS st -> LibRepA.CARS st') -> (is_head st' = 0 \/ is_head st' = is_head st) ->
      MemInvAo LIB hp AI glob_shzA F RNG' (refile_iA (sd_blocks d (bremsA fr (d_blocks d))) slot z' st' hn) s' m' c LA
               (lremsA fr (d_blocks d) LBL) errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_iA (sd_blocks d (bremsA fr (d_blocks d))) slot z' st' hn)
      /\ LIBX m' (refile_iA (sd_blocks d (bremsA fr (d_blocks d))) slot z' st' hn) (pws c) LA (lremsA fr (d_blocks d) LBL) HA.

  (** r2: a gz header's done field (gz_header.done at + 72), the one cell of the header inflateGetHeader writes *)
  Definition hdone_XA (hpd : Z) (a : Z) : Prop := hpd + 72 <= a < hpd + 76.

  (** (H) A NEW HEADER ID (inflateGetHeader): the same blocks and heap list as (S); the slot condition at the table is a
      premise; the frame adds the header's done field, written with its old value *)
  Definition refile_infHA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hn pv sp hpd : Z) (dn : word),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
      (* the slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      (* the call, from sp: its frame rule over the stream's footprint and the header's done field *)
      ac_lo F <= sp -> sp <= ac_sp F ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ (strm_XIA (bmapA (d_blocks d) LBL) pv st a \/ hdone_XA hpd a) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      (* the done field holds the same value before and after *)
      rw_cells psegs m (hpd + 72) [C4 dn] -> rw_cells psegs m' (hpd + 72) [C4 dn] -> AddrAU.img_hi <= hpd ->
      (* the call's post (an in-place call allocates nothing and keeps the statics) *)
      AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
      (* the stream's new representation: the same blocks; the slot condition at the table *)
      srep_infA m' (bmapA (d_blocks d) LBL) HA pv z' st' -> inf_blksA st' = inf_blksA st ->
      zt_slot_okA (d_t d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |} ->
      MemInvAo LIB hp AI glob_shzA F RNG (refile_iA d slot z' st' hn) s m' c LA LBL errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_iA d slot z' st' hn)
      /\ LIBX m' (refile_iA d slot z' st' hn) (pws c) LA LBL HA.
End RefileIS.
