(*                     (           ; owner of U_A27          ,                           ): U_A27's op walk OPWALK, SEGMENT B.
   mut_phB: from tr_A1's found exit (target_run+0x568) through the five operand reads (tr_B1), the 64 KiB cap, the call of
   dsl_zalloc (du zalloc_siteA_r2) to +0x2004: refused -> tr_C0 -> the skip join +0x2928 (rc 2); granted -> segment C
   (           's mut_phC). STATEMENT FIRST (         's request       ): mut_phB_stmt is what phase A (U27_G3) cites as its
   Section hypothesis PHB; its premises are exactly the A -> B interface of                , its model term mutB_rest is the rest of
   DslZlibD.op_mutateD (l.119-142) after the found-and-nonempty branch, written once here (the note line as U27_ML.mut_line, which
   is exactly op_mutateD's znote argument). THIS module (D17b.DU.Tr2.Pf.U27_PBS) holds the STATEMENT only (definitions, no
   lemma); the proof mut_phB : mut_phB_stmt ... is D17b.DU.Tr2.Pf.U27_PB, which imports it. After Section PhB closes:
   mut_phB_stmt {rc} zkill_def zkill_inf librep hp, mutB_rest {rc?} zkill_def zkill_inf kfb kind mode src sn. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_core.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U27_ML.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA U27_G2.   (* LAST: P27_C1, AtJoin *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section PhB.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).

  (** DslZlibD.op_mutateD l.119-142 (the found, nonempty source [src] of [sn] bytes; [kind] = the kind's code, [kfb] the flag,
      [mode] the choice(3)) at the instance PState / bptr / raw_malloc / ps_so / set_so_ps *)
  Definition mutB_rest (kfb : bool) (kind : Z) (mode : N) (src : list Z) (sn : Z) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
    o16 <- DslPrimD.dsl_u16 ;; l16 <- DslPrimD.dsl_u16 ;; mk <- DslPrimD.dsl_choice 255 ;;
    let off := o16 mod sn in
    let len := 1 + l16 mod sn in
    let mask := 1 + Z.of_N mk in
    let newn := if (mode =? 1)%N then (if off =? 0 then 1 else off) else sn in
    c <- DslPrimD.dsl_dup raw_malloc DslZlib.Lz (zfirstn newn src) 0 ;;
    match c with
    | None => ret DSL_SKIP
    | Some copy =>
        r <- (if (mode =? 0)%N then
                ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask), 0)
              else if (mode =? 2)%N then
                (let len' := if newn - off <? len then newn - off else len in
                 fb <- DslPrimD.dsl_fill (Z.to_N len') ;;
                 ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len')) copy, len'))
              else ret (copy, len)) ;;
        let '(copy', lenr) := r in
        znote ps_so set_so_ps (U27_ML.mut_line kfb mode sn off lenr mask) ;;;
        zreport ps_so set_so_ps (DslBytes.s "  out"%string) 0 copy' ;;;
        _ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD zkill_def zkill_inf) kind (Some (DslZlib.obj_of_kind kind copy')) newn ;;
        ret DSL_OK
    end.

  (** SEGMENT B's statement: the A -> B interface of          's                 (tr_A1's found exit, U27_WA.v) *)
  Definition mut_phB_stmt : Prop :=
    forall (F : actxP) (d0 d3 : DS) (st : PState) (m0 m3 : mem) (c3 : vmc) (LA LBL : list block) (errv : word)
           (kfb : bool) (kind : Z) (mode : N) (b1 sn p : Z) (slot : N) (o : DslZlib.zobj) (bs : list Z)
           (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y23 y24 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> frm0 fc -> AINV librep hp F d3 st m3 c3 LA LBL errv -> dinv d3 -> mf 0 d0 d3 -> arm_room d0 ->
      d_n_ok d0 < d_budget d0 -> d_n_liberr d0 < d_budget d0 -> d_n_skip d0 < d_budget d0 -> d_out_bytes d3 + 478 < 2^63 ->
      presP F (winArmP F) m0 m3 ->
      rw_cells psegs m3 (ac_sp F + 144) [C8 (wz 27)] -> rw_cells psegs m3 (ac_sp F + 264) [C8 (wz sn)] ->
      (exists scr, rw_cells psegs m3 (ac_sp F) [CB 48 scr]) -> (exists sc2, rw_cells psegs m3 (ac_sp F + 64) [CB 32 sc2]) ->
      (exists hl, rw_cells psegs m3 (ac_sp F + 272) [CB 232 hl]) -> (exists lc, rw_cells psegs m3 (ac_sp F + 1152) [CB 56 lc]) ->
      (slot < 16)%N -> h_p (nthN slot (d_h d3) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
      h_n (nthN slot (d_h d3) h_empty) = sn -> sn = zlength bs -> 0 < sn <= 65536 ->
      nthN slot (pws c3) 0 = p -> bytes_at psegs m3 p (to_bytes bs) -> Forall (fun b => 0 <= b < 256) bs ->
      (exists (pb : bptr) (Ab tb : Z), In (pb, Ab, tb) (lib_arena LA) /\ p = Ab + 16 /\ 16 + sn <= tb) ->
      kind = (if kfb then K_ZBUF else K_RAW) -> 0 <= b1 < 256 -> mode = Z.to_N (b1 mod 3) ->
      implM psegs (mutB_rest kfb kind mode bs sn d3) st (AtJoin librep hp F d0 m0)
        (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) y5 y6 y7 (wz b1) y9 (wz sn) y11 y12 y13 y14 y15 y16 y17
                 (wz p) y19 (wz (Z.b2z kfb)) y21 y22 y23 y24 (wz (ac_sp F + P_VH_END)) (wz 2) (wz kind) y28 y29 y30 y31)
            FR (wz P27_C1) fc None m3 (seg_rom psegs)).
End PhB.
