(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj).
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Local Notation wz z := (Z_to_bv 64 z).

 
Definition A_DSL_NOTE : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_dsl_note.
Definition NOTE_STACK_A : Z := 20480.

 
Definition strs_hasA (a : Z) (s : list Z) : bool :=
  existsb (fun p => (fst p =? a) && (if list_eq_dec Z.eq_dec (snd p) s then true else false)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.PenvA.A_SPINE_STRS.



Definition fmt_staticA (A : Z) (fmt : list Z) : bool :=
  strs_hasA A (removelast fmt) && (last fmt 1 =? 0) && PL.pass1_ok fmt.



Definition arg_staticA (w : word) (a : PL.parg) : Prop :=
  match a with
  | PL.PA_s s => strs_hasA (bv_unsigned w) s = true
  | PL.PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32
  | PL.PA_u u => 0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u
  | PL.PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned w = i mod 2^64
  | PL.PA_lu u => 0 <= u < 2^64 /\ bv_unsigned w = u
  | PL.PA_g _ => False
  end.
Fixpoint args_staticA (slots : list word) (args : list PL.parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => arg_staticA w a /\ args_staticA slots' args'
                  end
  end.

 
Definition vnote_dA (fold : bool) (l : list Z) (d : DS) : DS :=
  let n := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength l in
  let d1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_digest (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out_bytes d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d + n)) (if fold then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_digest d) l else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_digest d) in
  if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_terse d then d1
  else if 262144 <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written d + n then d1
  else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out_written d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written d1 + n)) (l :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out d1).

Section NoteSiteA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.

  #[local] Abbreviation MINVC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI glob_shzA).

  

  Definition noteWA (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actxA) (sp : Z) : list (Z * Z) :=
    [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_lo F, sp); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_lo F), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of sp);
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ);
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F)),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F))
        + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8);
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.V_A F + 144, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.V_A F + 168); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024)].

  

  Definition note_postA (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actxA) (d : DS) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (line : list Z) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.mem) (sp : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r : unit * DS) (s' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.mem),
      ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc' None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc' /\ snd r = vnote_dA true line d
      /\ MINVC F RNG' (snd r) s' m'
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 c line
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength line)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.winVA F) m m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (noteWA F sp) m m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m m'
      /\ (forall a, sp <= a < 2^64 -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)).

  Definition note_siteA_r2_stmt : Prop :=
    forall (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.mem)
           (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (fmt line : list Z) (args : list PL.parg) (A sp : Z) (stw : list word)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> MINVC F RNG d s m c ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 3 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A + NOTE_STACK_A <= sp -> sp + 8 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength stw <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_sp F -> sp mod 16 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u64s stw) ->
       
      fmt_staticA A fmt = true -> args_staticA ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.renders fmt args line ->
      PL.fp_calls (length fmt) fmt args = [] ->
      1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa line d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG RNG'
                              /\ note_postA F d c line m sp x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.V_A F)) (wz A) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DSL_NOTE) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs)).
End NoteSiteA.
