                                                                                                                   
                                                                                                                   
                                                                                                                  
                                                                                                                    
                       
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokCapsA MokPrimA MokCapsKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD LibInvD OIdef.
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

  Local Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).
  Local Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  Local Notation DB := (D17b.ASU.MokA.MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Local Notation KILLD := (z_killD (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)).

  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis CVM : D17b.ASU.MokA.MokCapsA.CAPS_VM.
  Hypothesis CSET : D17b.ASU.MokA.MokCapsA.SET_LAW.
  Hypothesis CCLR : D17b.ASU.MokA.MokCapsA.CLR_LAW.
  Hypothesis CZL : D17b.ASU.MokA.MokCapsA.ZLIFT_LAW.
  Hypothesis CAR : D17b.ASU.MokA.MokCapsA.ARENA_LAW REQOK.

  Theorem hput_lib_caps_DB : forall kind o n Xdrv kb c P, 0 <= c -> kind <> 0 -> D17b.ASU.MokA.MokPrimA.libp (Some o) = true ->
    OIdef.OI_D o -> Permutation (LibInvD.obj_blks (Some o)) P ->
    dspecT (DB Xdrv kb c (D17b.ASU.MokA.MokCapsA.capsp Xdrv P)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput Lz KILLD kind (Some o) n)
           (fun slot => DB Xdrv kb c (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d
                                    /\ nthN slot (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |})).
  Proof.
    intros kind o n Xdrv kb c P Hc Hk Hlib Hoi Hp.
                                                                                           
    eapply D17b.ASU.MokA.MokPrimA.hput_lib_DB.
    all: first [ eassumption
               | (eapply D17b.ASU.MokA.MokCapsKitA.flaws_lib; eassumption)
               | (intros d i Hf Hk0 Hi; eapply D17b.ASU.MokA.MokCapsKitA.put_lib_caps; eassumption) ].
  Qed.
End PutLib.
