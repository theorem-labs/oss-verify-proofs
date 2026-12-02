(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hgetAW.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

 
Definition HGETN_DEPTH_SA : Z := 4160.



Definition hgetN_cellSA (F : actxA) (RNG : footprint) (m : mem) (sp sA : Z) (sold : word) : Prop :=
  rw_cells psegsAUS m sA [C8 sold] /\ sA mod 8 = 0
  /\ ((exists FB, In (ds_fkblkA FB) (ac_fk F) /\ FB mod 32 = 0 /\ FB <> ac_fr F
                  /\ FB + SAU_DS_LOC <= sA /\ sA + 8 <= FB + SAU_DS_FKN)    
      \/ (sp <= sA /\ sA + 8 <= ac_sp F))
  /\ shz psegsAUS m sA 8
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG sA 8
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of sA) 1.

Section HgetNSiteSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  #[local] Abbreviation MINVC := (MemInvAc librep hp AI).

  Definition hgetN_postSA (F : actxA) (sp kind : Z) (d : DS) (s : PStateA) (c : vmc) (m : mem) (sA : Z) (sold : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32)
      (r : option (N * handle zobj) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (y1 y11 y12 y13 y14 y15 y16 y17 : word) (m' : mem),
      ms' = MS (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9
                    (wz (match fst r with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end))
                    y11 y12 y13 y14 y15 y16 y17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               FR (ret_pc x1) fc None m' (seg_rom psegsAUS)
      /\ s' = s /\ snd r = sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)
      /\ MINVC F RNG' (snd r) s' m' (set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      /\ 0 <= (match fst r with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) < 2^64
      /\ match fst r with
         | None => rw_cells psegsAUS m' sA [C8 sold]
         | Some (slot, e) => (slot < 16)%N /\ e = nthN slot (d_h d) h_empty /\ h_kind e = kind /\ h_p e <> None
                             /\ hp (h_p e) (nthN slot (pws c) 0) /\ 0 < nthN slot (pws c) 0
                             /\ rw_cells psegsAUS m' sA [C8 (wz (h_n e))]
         end
      /\ munch [(V_A F + 16, V_A F + 24); (sA, sA + 8); (sp - 64, sp)] m m' /\ wmono psegsAUS m m'
      /\ presFA AI F (fun a => winVA F a \/ sA <= a < sA + 8) m m'.

   
  Definition hgetN_siteSA_stmt : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (kind sp sA : Z) (sold : word)
           (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVC F RNG d s m c -> 0 < zlength (d_prog d) ->
      In kind [K_RAW; K_ZBUF; K_DEF; K_INF; K_GZ; K_FD] ->
      ac_sp F - ARM_STACK_A + HGETN_DEPTH_SA <= sp -> sp <= ac_sp F - SAU_DS_FRAME ->
      hgetN_cellSA F RNG m sp sA sold ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget Lz kind d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                              /\ hgetN_postSA F sp kind d s c m sA sold x1 x3 x4 x5 x6 x7 x8 x9
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc r s' RNG' ms')
        (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz sA) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)).
End HgetNSiteSA.
