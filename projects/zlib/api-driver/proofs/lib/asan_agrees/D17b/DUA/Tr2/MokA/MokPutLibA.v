(*         (MokTopA kit: PUT-LIB at the caps,                  K3; DEV r0           ): dsl_hput of a library object
   whose blocks are the pending ids P, from the frame [capsp Xdrv P] to CAPS with the slot holding the entry. It is
   MokPrimA.hput_lib_DB at F := capsp Xdrv P (MokCapsKitA.flaws_lib) with MokCapsKitA.put_lib_caps as the set law.
   One premise beyond K3's text: the object is a library object ([libp (Some o) = true]), so the entry needs no byte
   fact for SET_LAW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokCapsA MokPrimA MokCapsKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZHooksD LibInvD OIdef.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section PutLib.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.

  Local Notation LOGOK := (MokCapsA.LOGOK REQOK).
  Local Notation dspecT := (MokLogicA.dspecT NMAX).
  Local Notation DB := (MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Local Notation KILLD := (z_killD (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)).

  Hypothesis IOR : MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis CVM : MokCapsA.CAPS_VM.
  Hypothesis CSET : MokCapsA.SET_LAW.
  Hypothesis CCLR : MokCapsA.CLR_LAW.
  Hypothesis CZL : MokCapsA.ZLIFT_LAW.
  Hypothesis CAR : MokCapsA.ARENA_LAW REQOK.

  Theorem hput_lib_caps_DB : forall kind o n Xdrv kb c P, 0 <= c -> kind <> 0 -> MokPrimA.libp (Some o) = true ->
    OIdef.OI_D o -> Permutation (LibInvD.obj_blks (Some o)) P ->
    dspecT (DB Xdrv kb c (MokCapsA.capsp Xdrv P)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_hput Lz KILLD kind (Some o) n)
           (fun slot => DB Xdrv kb c (fun d => MokCapsA.CAPS Xdrv d
                                    /\ nthN slot (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |})).
  Proof.
    intros kind o n Xdrv kb c P Hc Hk Hlib Hoi Hp.
    (* the kit's Section arguments by unification; its hypotheses and ours by assumption *)
    eapply MokPrimA.hput_lib_DB.
    all: first [ eassumption
               | (eapply MokCapsKitA.flaws_lib; eassumption)
               | (intros d i Hf Hk0 Hi; eapply MokCapsKitA.put_lib_caps; eassumption) ].
  Qed.
End PutLib.
