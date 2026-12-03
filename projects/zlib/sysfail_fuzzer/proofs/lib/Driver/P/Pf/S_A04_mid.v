(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition S4_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x994)).      
Definition S4_BODY : Z := (addr! (AddrPS.f_dsl_step + 0x2d34)).      
Definition S4_STATICS : Z := AddrPS.d_sc_out + 956.                   

 
Definition s4_rest (slot : N) (hn' : Z) (z : zstrm) (ds : deflate_state) (level strategy : Z)
    : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
  bindD (dsl_bounded DslZlib.Lz DslZlib.SC_OUT) (fun oc : N =>
    let out_cap := Z.of_N oc in
    bindD (ZArmsGen.hd_get (ds_gzhead ds)) (fun gzh =>
      let '(ds', zr) := DeflateGz.deflateParams_pm gzh ds {| zc_input := []; zc_avail_out := out_cap; zc_strm := z |} level strategy in
      let rc := zr_rc zr in
      let '(_, pending, bits) := DeflateApi2.deflatePending14_m ds' in
      bindD (ZArmsGen.hstore slot DslZlib.K_DEF (ZO_def (zr_strm zr) ds') hn') (fun _ : unit =>
        bindD (DslZlibDS.znote ps_so set_so_ps
                 (DslBytes.s "def_params lvl=" ++ DslBytes.sdecZ level ++ DslBytes.s " st=" ++ DslBytes.sdecZ strategy
                  ++ DslBytes.s " rc=" ++ DslBytes.sdecZ rc ++ DslBytes.s " pend=" ++ DslBytes.udecZ pending
                  ++ DslBytes.s " bits=" ++ DslBytes.sdecZ bits ++ DslZlib.nl)) (fun _ : unit =>
          bindD (match zr_output zr with
                 | [] => DslPrimD.ret tt
                 | out => DslZlibDS.zreport ps_so set_so_ps (DslBytes.s "  out") rc out
                 end) (fun _ : unit =>
            bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr)) (fun _ : unit =>
              DslPrimD.ret (ZArmsD.rc_okZ rc))))))).

 
Lemma s4_split :
  ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps =
  bindD (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) (fun w =>
    bindD (dsl_choice 11) (fun lv =>
      bindD (dsl_choice 5) (fun stc =>
        let level := -1 + Z.of_N lv in
        let strategy := Z.of_N stc in
        bindD tget (fun t =>
          match w with
          | Some (slot, hn, z, ds) =>
              if negb (DslZlibS.zt_out_ok t) then DslPrimD.ret DSL_SKIP
              else
                let hn' := Z.lor hn DslZlib.DEF_USED in
                bindD (ZArmsGen.hstore slot DslZlib.K_DEF (ZO_def z ds) hn') (fun _ : unit =>
                  s4_rest slot hn' z ds level strategy)
          | None => DslPrimD.ret DSL_SKIP
          end)))).
Proof. reflexivity. Qed.

Section S4Mid.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  

  Definition s4_body_stmt : Prop :=
    forall (F : actxS) (d : DS) (m : mem) (sv : list word) (gp tp : word)
           (d4 : DS) (st4 : PState) (m4 : mem) (c4 : vmc)
           (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (level strategy pv scv : Z)
           (l0a l0b l2a : list byte)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      sactx_ok F -> arm_room d -> d_nbits d = 0 -> length sv = 13%nat -> gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc ->
      MemInvSc librep hp F d4 st4 m4 c4 -> dinv d4 -> BlkDef.dblk d4 -> mf (6 + GzCloseM.GZCLOSE_TICKS_S) d d4 ->
      (slot < 16)%N ->
      nthN slot (d_h d4) h_empty = {| h_kind := DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hn DslZlib.DEF_USED |} ->
      0 <= hn < 2^64 ->
      pv = nthN slot (pws c4) 0 -> 0 < pv < 2^64 ->
      -1 <= level <= 9 -> 0 <= strategy <= 4 ->
      rw_cells psegsS m4 AddrPS.d_sc_out [C8 (wz scv)] -> scv <> 0 ->
      rw_cells psegsS m4 (ac_sp F - S_DS_FRAME) [CB 64 l0a; C4 (wz 0); CB 44 l0b; C8 (wz hn); CB 108 l2a; C4 (wz 0)] ->
      rw_cells psegsS m4 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
      presS F (winArmS F) m m4 ->
      implM psegsS (s4_rest slot (Z.lor hn DslZlib.DEF_USED) z ds level strategy d4) st4
            (arm_postS librep hp F 4%N d m sv gp tp)
            (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) gp tp x5 x6 x7 (wz (ac_sp F + S_V_OFF)) (wz 2) (wz scv)
                     x11 x12 x13 x14 x15 x16 x17 (wz pv) (wz level) (wz strategy) (wz S4_STATICS)
                     x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                FR (wz S4_BODY) fc None m4 (seg_rom psegsS)).
End S4Mid.
