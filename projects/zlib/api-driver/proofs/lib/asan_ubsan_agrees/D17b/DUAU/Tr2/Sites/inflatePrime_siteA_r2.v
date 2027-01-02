(*                      (row AU_A19,               owner2;         R3, R7,    ,     ,    ,    ; DRAFT for            's    ):
   AU SITE inflatePrime_siteA_r2, the ASan+UBSan (AU) twin of the UBSan arm-level site                                 
   (         , md5         ; proved by                                                ; its plain twin                   ),
   carried to the AU vocabulary D17b/DUAU/Tr2 over the FREE librep / hp in the arm-level form of my sites/au/deflatePrime_siteO_r2
   (8f5f8107: the same kind of site, a pure library call on a slot's stream, the slot re-filed; no hook, no allocation).
   Tree path D17b/DUAU/Tr2/Sites/inflatePrime_siteA_r2.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflatePrime_siteA_r2.
   Use as a Section Hypothesis named inflatePrime_siteA_r2 : inflatePrime_siteA_r2_stmt librep hp AI glob_shzA.
   THE SITE: inflatePrime(strm, bits, value) called from an inlined arm at sp = ac_sp F on the stream of a K_INF slot [slot]:
   r2 AU arm 19 [mv a0,s2 ; mv a1,s4 ; mv a2,s3 ; jal inflatePrime] (ra target_run+0x215c).
   Model: the DU twin's, [InflateApi2.inflatePrime_m ist bits value = (ist', rcv)], a0 = rcv, the slot re-filed with (z, ist') at
   the same n. The DU twin has no state premise; none here.
   Against the DU twin (each forced by the AU build, as in deflatePrime_siteO_r2):
   - MemInvAc (librep hp AI glob_shzA, at the footprint RNG) in and out, actx_siteA / fpA in place of pactx_ok, presFA AI over
     winVA in place of presP over winVP, ArmSpecA.dinv d in, RTlsA.RATP_A, the call as evtF over RNG; the exit FP registers
     FR' existential, as the DU twin;
   - ONE STRONGER POST CONJUNCT: dinv d' at the re-filed D-state (the DU post has none; as my       'd deflatePrime_siteO_r2,
     so the arm keeps ArmSpecA.dinv across the call): true since d' differs from d only in the slot's h_p, at the same kind
     K_INF and the same n;
   - the stack room as one premise an arm discharges from MemInvAc (stk_shz0 at ac_sp F over IPRIME_STACK_A, with
     IPRIME_STACK_A_room). The r2 AU inflatePrime (          dis/inflatePrime.au.dis): one 16-byte frame (inflatePrime+0x0
     add sp,sp,-16 ; sd ra,8(sp)), no call but the __asan_report_* error paths: 16.
   The r2 AU inflatePrime's ASan checks read the shadow of the z_stream and state fields it touches (inflatePrime+0x1ec ..
   +0x258 are their report calls); those are the representation's facts (librep), not premises here. No DU premise is dropped;
   one premise is added (the stack room); nothing else differs. Statement only; proof owner: as             assigns (the DU
   twin's is       ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_INFLATEPRIME_r2 : Z := AddrAU.f_inflatePrime.
(** the stack an inflatePrime call uses below its sp (its 16-byte frame; no call but the ASan report paths) *)
Definition IPRIME_STACK_A : Z := 16.
(** the room check: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma IPRIME_STACK_A_room : IPRIME_STACK_A <= ARM_STACK_A.
Proof. unfold IPRIME_STACK_A, ARM_STACK_A. lia. Qed.

Section IPrimeSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the call's post (the DU twin's): back at the arm's return address with sp, gp, tp and the callee-saved registers,
      a0 = rc; the invariant closed at the slot re-filed with the primed state; the arm-level preservation over V *)
  Definition iprime_postA_r2 (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state) (hnv bits value : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(ist', rcv) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflatePrime_m ist bits value in
    let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)
                   {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_INF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_inf z ist'); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |}) in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ MemInvAc librep hp AI glob_shzA F RNG d' s m' c
      /\ dinv d'
      /\ presFA AI F (winVA F) m m'.

  (** THE SITE: inflatePrime(strm = slot's z_stream, bits, value) from an inlined arm at sp = ac_sp F, the relation at [m]
      with V's cell record [c], slot [slot] a K_INF stream *)
  Definition inflatePrime_siteA_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (slot : N) (z : zstrm) (ist : inflate_state) (hnv bits value : Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> dinv d ->
      (slot < 16)%N ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_INF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_inf z ist); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |} ->
      -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 ->
      (* the room below the call sp (an arm has it over ARM_STACK_A in MemInvAc; IPRIME_STACK_A_room) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) IPRIME_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (iprime_postA_r2 F RNG d s m c slot z ist hnv bits value x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0)) (wz bits) (wz value) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_INFLATEPRIME_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
End IPrimeSiteA.
