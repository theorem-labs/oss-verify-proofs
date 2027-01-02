(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the staged form-A text                            re-pathed by tool (names moved under Orig: 1) *)
(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier, step 2, slice 1):
   THE BRIDGE AN ARM's WALK USES AT want_def's SITE. An arm that walks the machine against the model reaches the
   slot's stream as want_def's answer, in a model state later than the entry state; the carrier's fact for it is a
   MODEL fact about want_def at the entry state (BlkKeepC.dT_want_def_blk: want_def keeps dblk and its answer has
   dsk_blk). SpineTall.implMD_tall conjoins such a fact to a machine refinement's post:
   - [want_def_site_blk]: a refinement of [want_def d] with post Q is one with post Q and (dblk of the result state
     and WK of the answer), given dblk d;
   - [want_def_site_blk_pre]: the same from bud_pre d (the P form's last premise, ArmBudU.arm_stmtUxP);
   - [wk_some]: WK of a present answer is dsk_blk of its stream.
   Arm 4 on the original image (       's Orig/DU/Sp/A4, which has no guard code) reads its stand-in SD_BLK here.
   A NEW standalone text; no existing text is touched. No open proof and no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslZlibD ZArmsD ZArmsGen ArmSpec VmRep BudKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require SpineTall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import BlkKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require ZRK.KReplay.
Ltac2 kr_t_BlkSite () := "C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Malloc4aptrC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b7DslSpec8BlkKeepC?dT_want_def_blkC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec5Monad1MC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec8ZArmsGen6hstoreC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Malloc4optrC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc8ProgDeps4bptrC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6BlkDef4dblkC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6BudDef4dbudC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec5Monad5implMC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface4parrC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b7DslSpec8BlkKeepC2WKI47Corelib7Numbers7BinNums1N00I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface5zstrm00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec9SpineTall;implMD_tallI47Corelib4Init9Datatypes4list00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec8ZArmsGen8want_defI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec9SpineTall3atTC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec9SpineTall4stTvC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Common5Keeps4tallC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec9SpineTall6dspecTI99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6PState6PState00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc8ProgDeps:raw_mallocC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc8ProgDeps8raw_freeC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6PState5ps_soC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6PState9set_so_psI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslZlib2zt00I89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslZlib4zobj00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec8ZArmsGen4defhI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6BudDef7bud_preK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addc:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b7DslSpec7BlkSiteAwant_def_site_blkC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState7d_stepsK47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6BudDef5BUD_WC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6BudDef5BUD_F".   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation WANT := (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps).

(** WK of a present answer is dsk_blk of its stream *)
Lemma wk_some : forall slot hn z ds,
  WK (Some (slot, hn, z, ds)) -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
Proof.
ltac2:(ZRK.KReplay.run1 (kr_t_BlkSite ()) [] "h01Hh12dsh22hnh34sloth41zp;2p;4p;1p10000p4p70R0p10015R1p4p710R2p8P0p1002Op4p710R3p8P0p1003PR0p4p710R4p8p1004\p4p70R5P2p8P5P3p8P5P4p8p1005ap4p70R4p1006jp4p710p8P4p10082p4p710p8P4P1p4p7210p8P4P0p4p7210p8P4p1009:p4p710R0p8P4p1009XR1p4p7210R5p8P4p100:5p4p73110R4p8p100;:p4p711R3P0p8P3P5p8P3P4p8p100<Jp4p70R3P0p8P3P1p4p710p8P3P5p8P3P4p8g00=Yj20Tg00>9j41Tg00>Yj23Tg00?;j12Tg00@HR4g00@fR3g00ADR5g00BWR11043R0/05R2/01P2P1P0P5P4P3f3f2C1f1C1f0R3C1'3#2P3W0W1W4W2W3o"). Qed.

(** want_def's site: the machine post, conjoined with the model's fact *)
Lemma want_def_site_blk : forall segs (d : DS) (s : PState)
    (Q : option defh * DS -> PState -> machine_state -> Prop) ms,
  dblk d ->
  implM segs (WANT d) s Q ms ->
  implM segs (WANT d) s (fun r s' ms' => Q r s' ms' /\ (dblk (snd r) /\ WK (fst r))) ms.
Proof.
ltac2:(ZRK.KReplay.run1 (kr_t_BlkSite ()) [] "h02dxh12Exh21Hh32KDh41Qh51dh62d0h72msh81ph91sh:4segsh;2sxh<2w0p;1p;3p;2p;7p;6p;5p;4p;:p;8p;9p100<Jp4p70g00D8R0p4p7210p8g00EJj1HTg00Ejj3GTg00G6j18Tg00=Yj22Tg006jj23Tg00:5j79Tg00GXj67j7Bj8CTg00?;j15Tg00Hfj26Tg00IAj34j1>Tg009Xj30Tg00JKj31Tg00Jhj5Fj2?Tg00L3j3;Tg009:j6=Tg00M9j4@TP0l:ATg0015l9DTg00NFR0g005aR1g00OOR2g00P^R3g00QkR4g00S1R5f0R6FBp=:P0P1P2P3P4P5f1R7P6GCp=EP0P1P2P3P4P5f2R8P7P6M9Dp=<g00T;#Hg00U:g00V;5G1R9g00W>#8R:/29R;g00XHR<p-0[\0[f3R=,31P0f5R>P;f4R?#:P=P8P7F9f6P:P0P1P2P3P4P5E7R5P>P?1316%57'6X69X<:R1P=P8P6f7?476P9f8R=12;0R4P:P1A0;06R390:9A1:93A1;06DFX841E683;X09A<=7?P8P6E=W1X;0X09P:%>>P51?:1C@eM:AW2W3X7<W4X90W5W:o"). Qed.

(** the same from the P form's last premise *)
Lemma want_def_site_blk_pre : forall segs (d : DS) (s : PState)
    (Q : option defh * DS -> PState -> machine_state -> Prop) ms,
  bud_pre d ->
  implM segs (WANT d) s Q ms ->
  implM segs (WANT d) s (fun r s' ms' => Q r s' ms' /\ (dblk (snd r) /\ WK (fst r))) ms.
Proof.
ltac2:(ZRK.KReplay.run1 (kr_t_BlkSite ()) [] "h03ms'h11rh22s'h32BPh41Hh52H0h62KDh71Qh82_Hh93_H0h:1dh;2msh<1sh=4segsp;1p;3p;2p;7p;4g00EJj1ETg00Ejj3DTg00G6j1<Tg00=Yj2:Tg00YOj2CTg00:5j78Tg00ZZj1;Tg00[8j29Tg00[Tj23Tg00\1j25Tg00\Nj24Tg0082j36Tg006jj20Tg00HfR0j21Tg00JKj3@Tg009Xj3?Tg00?;j1>Tg00\kj7=Tg00GXj7ATg00^Fj4BTg00NFR1g005aR2g00OOg00P^g00Qkg00S1f0R3FAp=7P2g00U:R4g00V;R5P3CBp=2g00T;#EAD245R5g00W>#<R4/:5R6g00XHR7p-0[\1[f3R8,C2P1f5R9P6f4#7P8f2R:f1R;F8P0g00_Q#;R<%29R='9g00`6R>13=<'5g00a?R='4=6291029'1P1f7R?P6f6#7P9P?P:P;P3O3A@45:,02A?45:#>'1R4'1X07X21X16P8F8P;%2?,9<f8R8#2/3<,5>/4==6281028'1P0f9R0#2/3<,5>/4==6201020P1f;R5P6f:R9#7P0P5P:P;P3O3/14X07X21X16P?F8P3%25/3<,5>/4==625f<R=,02f>f=P=P5P9P3P8F=W6W9P;P3O2n2001000000120000000W5W8P;P3O2n2001000000120000000W4W3X;7W7X<1W:W=o"). Qed.
