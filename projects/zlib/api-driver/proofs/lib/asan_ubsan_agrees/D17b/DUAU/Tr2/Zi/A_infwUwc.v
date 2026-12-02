(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwUwc.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals, return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 shared top, the UWC socket,           ;       's        cut, agreed        /       ; r1
           PRE gains       's        facts 1-4 (CSP = FA, NF = FK in LB, lo <= CS, the objects in heap blocks); r2
           tp = RATP_A and strm->zalloc = the hook (             ); r3         WDW s (             )): the
   statement the top cites for updatewindow in cases G and D (the window unset: the zalloc hook grants or denies).
   Split form (             ): the model goal is `bindD (zliftD .. (fun hk => Inflate.updatewindow hk s src e copy)) KD`,
   KD any DS-level continuation; for each outcome the continuation premise is an implMDA at lv5_RU.        proves it
   (uw_hookA, lmemA_client, uw_twin_seqA); the top reaches it through A_uwGDm.zliftD_split_pureA.
   PRE: what the top has at updatewindow's entry (tail_uwA's registers, LMEMA of the leave's state, the output's place
   and footprint, the window-unset facts,       's        heap / stack / D-state list).
   POST:       's uw_hook_postA heap / D-state / client frame, with LMEMA at lv5_RU: unchanged state at v (deny), or at
   an SEQ twin of the model's state at v' = v with the new window (grant). Statement only.
   r4 (11-01): the grant's state is named (uw_core over uw_fresh at the granted block), so case W's continuation
   can relate it to the model's grant.
   zlib 1.4 (                 , STATEMENT EDIT): the callee-saved registers s2 .. s11 (x18 .. x27) at updatewindow's
   entry are ANY words, the same at lv5_RU (updatewindow keeps them; A_uwhookA.uw_hook_okA takes them as they are).
   The 1.3.1 statement fixed nine of them to the values the 1.3.1 inflate held there (ZP, left, shadow NF, copy,
   shadow (S + 8), NF, have, SHB, out); the 1.4 inflate holds others (      's J6A/InflA_CallWb.inflate_call_uwA:
   x21 = SHB, x23 = ret, x24 = shadow NF, x25 = NF, x27 = have, x20 / x22 / x26 free), so the fixed form is false at
   1.4. The top (A_infwWJ) names the values it has; the socket's proof never read them. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq HarnessFacts.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Lv5a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDA A := (MD PStateA aptrA DslZlib.zt DslZlib.zobj A).
Local Notation mem := (word -> option byte).
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.
Local Notation icvA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
Local Notation wz z := (Z_to_bv 64 z).

(** the call constants with a new window W of WN bytes (a grant), the rest as v *)
Definition icv_setwA (v : icvA) (W WN : Z) : icvA :=
  let open_ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ICVA in
  open_ (InflCtx6a.ca_sp v) (InflCtx6a.ca_R0 v) (InflCtx6a.ca_ZP v) (InflCtx6a.ca_S v) (InflCtx6a.ca_I0 v)
        (InflCtx6a.ca_P0 v) W (InflCtx6a.ca_NI v) (InflCtx6a.ca_NO v) WN (InflCtx6a.ca_flush v)
        (InflCtx6a.ca_TOT0 v) (InflCtx6a.ca_fa v) (InflCtx6a.ca_ff v) (InflCtx6a.ca_opq v) (InflCtx6a.ca_NF v)
        (InflCtx6a.ca_CSP v) (InflCtx6a.ca_SCR v) (InflCtx6a.ca_FK v) (InflCtx6a.ca_L v) (InflCtx6a.ca_LB v)
        (InflCtx6a.ca_hd v).

(** a client address either side agrees on (      's A_uwhookA.eqonU) *)
Definition eqonUA (m m' : mem) (a : Z) : Prop :=
  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).

Section Uwc.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition uwc_stmtA : Prop :=
    forall (A : Type) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
           (st : PStateA) (LB : list ablock) (v : icvA) (s : inflate_state) (c : icall) (r : iregs) (M : mem)
           (F : bvmap 5 word) (fc : bv 32) (lo : Z) (KD : option inflate_state -> MDA A)
           (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop)
           (x3 x4 x5 x6 x7 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      let sp := InflCtx6a.ca_sp v in let ZP := InflCtx6a.ca_ZP v in let S := InflCtx6a.ca_S v in
      let P0 := InflCtx6a.ca_P0 v in let NO := InflCtx6a.ca_NO v in let NF := InflCtx6a.ca_NF v in
      let CSP := InflCtx6a.ca_CSP v in let FA := InflCtx6a.fa_ofA (InflCtx6a.ca_sp v) in
      let copy := ir_out r - ir_left r in
      (* PRE: the relation, the copy, the output *)
      InflCtx6a.ictxA v -> InflCtx6a.IAFP v RNG -> InflCtx6a.LMEMA v (mkW s c r) M ->
      0 <= copy < 2 ^ 31 -> copy <= ir_put r -> 0 <= ir_put r <= NO ->
      (P0 + NO <= CSP - InflCtx6a.IA_CSTK \/ CSP <= P0) -> rng RNG (P0 + ir_put r - copy) copy ->
      (0 < copy -> CalleeF6a.win_shad_rng RNG (P0 + ir_put r - copy) copy) ->
      (* PRE: the window unset *)
      is_window_blk s = None -> InflCtx6a.ca_WB v = 0 -> InflCtx6a.ca_WN v = 0 ->
      is_wsize s = 0 -> is_whave s = 0 -> is_wnext s = 0 -> arr_len (is_window s) = 0 -> 8 <= is_wbits s <= 15 ->
      InflateIeq.WDW s ->   (* r3 (             ): POST's SEQ carries WDW, which needs is_sane *)
      (* PRE: the heap, the stack, the D-state (             ) *)
      AHEAPa L RNG (psa_m st) LB M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      A_hookStmt.hook_ciA CI ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      ATOP + 4096 <= lo -> lo <= CSP - 112 - A_hookStmt.HOOK_STACK_A ->
      CSP <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> stk psegs M lo CSP ->
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT M d -> 0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      (* r1 (             ): the callees' sp is FA, the hbuf frame is inflate's fake frame (a block of LB), the stack
         reaches the callees' stack, and the objects LMEMA reads lie in heap blocks of LB *)
      CSP = FA -> NF = InflCtx6a.ca_FK v ->
      x4 = wz RATP_A -> InflCtx6a.ca_fa v = A_hookStmt.A_FA_ZALLOC ->
      In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0)
            (InflCtx6a.ca_FK v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)) LB ->
      lo <= CSP - InflCtx6a.IA_CSTK ->
      (exists p A0 k, In (HB p A0 k) LB /\ A0 <= S /\ S + 7176 <= A0 + k) ->
      (exists p A0 k, In (HB p A0 k) LB /\ A0 <= ZP /\ ZP + 112 <= A0 + k) ->
      (exists p A0 k, In (HB p A0 k) LB /\ A0 <= InflCtx6a.ca_I0 v /\ InflCtx6a.ca_I0 v + InflCtx6a.ca_NI v <= A0 + k) ->
      (0 < NO -> exists p A0 k, In (HB p A0 k) LB /\ A0 <= P0 /\ P0 + NO <= A0 + k) ->
      (* the continuation at lv5_RU, for each outcome *)
      (forall (so : option inflate_state) (d' : DS) (st' : PStateA) (RNG' : footprint) (m' : mem)
              (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (nb : list (N * (aptrA * Z))) (NL : list ablock),
         fp_le RNG RNG' ->
         d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1)) ->
         AHEAPa L RNG' (psa_m st') (NL ++ LB) m' -> psa_so st' = psa_so st ->
         aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' ->
         mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo CSP ->
         (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB CSP a ->
            ~ A_hookStmt.hook_XA a -> ~ (S + 68 <= a < S + 96) ->
            ~ (shadow_of (CSP - InflCtx6a.IA_CSTK) <= a < shadow_of CSP) -> eqonUA M m' a) ->
         match so with
         | None => nb = [] /\ NL = [] /\ InflCtx6a.LMEMA v (mkW s c r) m'
         | Some s1 =>
             exists (b : N) (p : aptrA) (A0 : Z) (s'' : inflate_state),
               b = Z.to_N (d_alloc_n d)
               (* r4 (11-01): the twin is the grant with memory's bytes as its garbage, so the continuation can tie it
                  to the model's grant and read its carrier *)
               /\ (exists g', s'' = HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g') (ic_outbuf c) (ir_put r) copy)
               /\ nb = [(b, (p, req_fa (2 ^ is_wbits s) 1))]
               /\ NL = [HB p A0 (req_fa (2 ^ is_wbits s) 1)]
               /\ InflateIeq.SEQ s1 s''
               /\ InflCtx6a.ictxA (icv_setwA v (A0 + A_hookStmt.HOOK_HDR_A) (2 ^ is_wbits s))
               /\ InflCtx6a.IAFP (icv_setwA v (A0 + A_hookStmt.HOOK_HDR_A) (2 ^ is_wbits s)) RNG'
               /\ InflCtx6a.LMEMA (icv_setwA v (A0 + A_hookStmt.HOOK_HDR_A) (2 ^ is_wbits s)) (mkW s'' c r) m'
         end ->
         implMDA RNG' (KD so d') st' Q
           (MS (mkR (wz InflA_Lv5a.lv5_RU) (wz CSP) x3 x4 t0 t1 t2 (wz sp) (wz FA)
                    (wz (match so with None => 1 | Some _ => 0 end)) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (ret_pc (wz InflA_Lv5a.lv5_RU)) fc None m' (seg_rom psegs))) ->
      implMDA RNG
        (bindD (zliftD (amallocD RESV) afreeD req_fa G0
                  (fun hk => Inflate.updatewindow hk s (ic_outbuf c) (ir_put r) copy)) KD d) st Q
        (MS (mkR (wz InflA_Lv5a.lv5_RU) (wz CSP) x3 x4 x5 x6 x7 (wz sp) (wz FA) (wz ZP) (wz (P0 + ir_put r)) (wz copy)
                 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz AddrAU.f_updatewindow) fc None M (seg_rom psegs)).
End Uwc.
