(*        (seat of             )             A LABELLED TRIAL EDITION of u0's cut (        , whose own header
   follows): NOT THE ROW OWNER's EDITION (the Orig row is           's), UNREAD. It ADDS, where u0's marker lines
   stand, the walk of the ORIGINAL (issued zlib 1.4, no patch 02) inflateCopy's changed code at the UBSan build:
   `issued_dist_in`, `issued_dist_out` and `lendist_step` (+ 0x188 .. + 0x1f8: ONE range test, lencode's, and both
   stores under it: in the place of the patched lencode_step AND distcode_step). Every other line is u0's cut. *)
(* u0             A              CUT of the patched DU/Zi/ZiCopyWalkULem.v for the ORIGINAL UBSan image, on
               's decision of           (                                                                            
   two-walk-pieces-need-an-owner-2014). NOT THE ROW OWNER's EDITION (the Orig row is           's), NOT OWNER-BUILT,
   UNREAD. The mover refuses the whole text because two of its 57 items cite code of inflateCopy that differs between
   the patched and the original zlib (inflateCopy + 0x188, + 0x1d8). This cut keeps, VERBATIM, the 53 items that name
   no image address and memcpy_Z (which names memcpy's entry by its symbol only), and DROPS three items: lencode_step,
   distcode_step (the changed code) and copy_tail (its proof calls the two). Each dropped range is one marker line.
   Nothing else is changed. The three dropped lemmas need an owner for the original inflateCopy; Orig/DU/Zi/
   ZiCopyTailU.v cites two of them and stays red until then.
   the                                             , 729 lines. *)
(** * DU/Zi/ZiCopyWalkULem: helper lemmas of ZiCopyWalkUProof (pc-inflate). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From stdpp Require list_basics.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU ZiCopyU ZiCopyWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require H_uwrunU.   (* zlib 1.4: memcpy_Z0 (whave may be 0), cb_split3 / cb_merge3 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiCopyWalkULem () := KReplay.lz_vm "##F?I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C!sF15Logic3iffC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8rw_cellsC:!slU4D17b2DU5DUImg5psegsK!u=A2I!t|Z5Cells4cell00K!skf1C!yR@7Z_to_bv!t9g2!skg5!vx<3nat!zc/!sE71!yU23Nat;of_num_uint!sd26!z_%4uint01!sC27Decimal!sD%9!sD@2!sD@:!sD@1!ybB1I!{y8and00C56Stdlib6ZArith6BinInt1Z3add!sC<6of_natC!wu`5csize!w6,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#4&$!#58=Z!#4kH1!t|??eq_proper_proxyC<!#30\2Zi>ZiCopyWalkULem1L>!#41&_cons2!tY?NReflexive_partial_app!vX>!sa,:respectful!sM5>!sM+_Prop@and_iff!t#HFr!tb,!vD/!sY>I!sY,!sc0!s\7!xj3=iff_!u}+I4!{0&9micromega:ZM!s1';!{E%!wj$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#;Q<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#5I>!uq$1!vX<8B!uJ&C!y%@CZ!sT$Checker_soundK!#6E62eq!#6_3!t\-bool!#B:-!sF8!#7G82eq!xp8!tt-=!tt0C!zY<4fi!u5/!#5U51!#Am76eq_ind!||E;!}V'ityC;!#5N_;!#5N,8is!#5I$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Ltac bf K := first [br_f K; try clear K | idtac].
Ltac bt K := first [br_t K; try clear K | idtac].

(** a window list inside another (sub_fp), by lia *)
Ltac subfp := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [outside] in *; repeat match goal with |- _ /\ _ => split end; try exact I; lia.

(** carry every visible cell of memory [m0] to [m1] across [munch W m0 m1] (the ones whose range misses W, by lia) *)
Ltac xport_all m0 m1 MU WM :=
  repeat match goal with
  | H : rw_cells ?sg m0 ?A ?cs |- _ =>
      let H' := fresh "Hx" in
      first [ assert (H' : rw_cells sg m1 A cs)
                by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]);
              clear H; rename H' into H
            | idtac "xport: dropping" H; clear H ]
  end.

Section L.
  Context {rc : runConstT}.

  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) s Q ms,
    evt psegs (fun ms' => implM psegs c s Q ms') ms -> implM psegs c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.
  Lemma implM_getD' : forall {A} (f : DS -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj A) d s Q ms,
    implM psegs (f d d) s Q ms -> implM psegs (bindD getD f d) s Q ms.
  Proof.
    intros A f d s Q ms H0. unfold bindD, getD.
    eapply implM_bind with (Q1 := fun a s' ms' => a = (d, d) /\ s' = s /\ ms' = ms).
    - apply implM_ret. apply evt_done. auto.
    - intros a s' ms' (-> & -> & ->). cbn [fst snd]. exact H0.
  Qed.
  #[local] Abbreviation MDZ := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).
  Lemma implM_ret_then : forall {B} (X : unit -> MDZ B) d s Q ms,
    implM psegs (X tt d) s Q ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B X d s Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d) /\ s' = s /\ ms' = ms).
    - apply implMD_ret. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
  Lemma implM_modify_ret' : forall {B} (f : DS -> DS) (b : B) d s (Q : B * DS -> PState -> machine_state -> Prop) ms,
    evt psegs (Q (b, f d) s) ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B f b d s Q ms H0. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. apply implMD_ret. exact H0.
  Qed.

  (** a client range lies above the stack pointer or below ATOP (an image static or a heap block) *)
  Lemma rclient_below_or_above : forall st LB m SP A n, RHEAP st LB m -> rclient_range LB SP A n ->
    SP <= A \/ A + n <= ATOP.
  Proof.
    intros st LB m SP A n HP [H|[H|(b & Hb & H1 & H2)]].
    - left; lia.
    - right. destruct H as (H1 & H2 & _). pose proof (@ATOP_lo rc). lia.
    - right. pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia.
  Qed.

  Lemma sd_alloc_n_self0 : forall (d : DS), sd_alloc_n d (d_alloc_n d) = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d (d_alloc_n d))).
  Proof. intros []; reflexivity. Qed.

  (** cell lists, field by field (the stepper finds a load's cell by its exact address, and computes a cell's size in
      unary: a big byte run is kept apart, see [hide]) *)
  Lemma rw_cells_cons2 : forall m A c1 c2 cs,
    rw_cells psegs m A (c1 :: c2 :: cs) <-> rw_cells psegs m A [c1] /\ rw_cells psegs m (A + Z.of_nat (csize c1)) (c2 :: cs).
  Proof.
    intros. change (c1 :: c2 :: cs) with ([c1] ++ (c2 :: cs)). rewrite rw_cells_app. cbn [cells_size].
    rewrite Nat.add_0_r. reflexivity.
  Qed.

  (* zlib 1.4 (                 ): 14 cells (ZiCopyWalkU.is_cells: whave at S + 76 between two byte runs) *)
  Lemma is_cells_split : forall m S strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5,
    rw_cells psegs m S (is_cells strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) <->
    rw_cells psegs m S [C8 (Z_to_bv 64 strm)] /\ rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 mode)]
    /\ rw_cells psegs m (S + 12) [CB 56 b1] /\ rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)]
    /\ rw_cells psegs m (S + 72) [CB 4 b2] /\ rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 whave)]
    /\ rw_cells psegs m (S + 80) [CB 8 b2'] /\ rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 win)]
    /\ rw_cells psegs m (S + 96) [CB 24 b3] /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 lc)]
    /\ rw_cells psegs m (S + 128) [C8 (Z_to_bv 64 dc)] /\ rw_cells psegs m (S + 136) [CB 24 b4]
    /\ rw_cells psegs m (S + 160) [C8 (Z_to_bv 64 nx)] /\ rw_cells psegs m (S + 168) [CB 7008 b5].
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiCopyWalkULem ()) [] "#&0zp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1pB1000g002]S19Q!s%$g003;S1:Q18O1S1;!s<$!s+5!s5,g003[S1<g0044S1=g005:S1>f?f>g006BS1?g006bS1@g007gS1Ag008lS1BQ17f=O2S1CO1S1DQ1?Q!sK$9RS1EQ!sF%<O2S1FO1S1G!sF+:WS1Hg00;\S1IQ!s%~!s%lg00<;!w]%O1S1J!s1,K!s1'!s$;S1L!sIC!s$CS1Mf;O2S1N!va%Q!v|+:O2S1OO1S1P!sA'HQ1Jf9O2S1Q!sT38O2S1RO1S1S!sT-Kf7O2S1T!s9'A!sT&6O2O1S1U!sQ-Lf5O2S1V!sQ34!sQ%W!s>33!s>%X!si02O2S1Y!sQ31!sQ%Z!sQ+g00<Zg00=9g00=Vg00>4S1[Q1[g00>Rg00?0!vC1\f0O2S1]g00?NS1^Q1@O1O3S1_O3S1`O3S1aO3S1bO3S1cO3S1dO3S1eO3S1fO3S1gO3S1hO3S1iO3S1jO3S1kO3O4g00?nS1lQ1=Q!|%%!tu'DQ!t6-mO4S1n!sK'g00@IS1o!|V$@fS1pg00AFS1qQ1D!u&$2S1rQ1kO4S1sO2O2g00BJS1tp-0Q!}H$CDS1u!sv&@f?!vR3>O2S1vO1S1w!xY-!}C$x!w9-M!};%y!x}3!yi$zO1S1{!yS0!yk$|!sT3!yi$}O1S1~!yS08O2S20!ti37!x=$21!xh06O2S22!sQ35!sQ%3!s>'W!sZ03O2S24!sZ32!sZ%5!sQ-\f1O2!wT-26O3S27O3S28O3S29O3S2:O3S2;O3S2<O3S2=O3S2>O3S2?O3S2@O3S2AO3S2BO3O4Q!x_+!wB-w!t1/CO4S2D!sK'Q1of?Q1pQ1qQ1w!xP&2EQ2BO4S2FO2S2Gf0Q1lQ2D!t&-!s]$g00D5S2HQ15O1S2IO2S2J!tB'x!tB/K!tg0!tB%2H!#9C'DSS2LQ!#9F$O1S2MO1S2NO2S2O!su'y!su/P!su>Q2LQ!#:+'2QO1S2RO2S2!#3D'{!sp/T!sp?!ss&4O1S2U!}i+2VO!x}+|!sr/W!tdB!sj/X!sj,~!sj/Y!t^B!ta&2!vK&S2ZO1S2[!s}'\O1S2]!t&+20!t&/^!ubE2ZO!#4J+2_!so,1!so/`!soC!x-$a!sm'b!sm,!{R0c!t^F!s%$!ub'd!tk/e!s|,3!s|/f!s|=6!s`%g!wB,W!s`/h!s`<2Q!s`%i!tB,4!s`/j!s`=\!s`%k!s`,5!s`/lO4!uwA[!uj/mO2Q26O4O2!s$;S2nQ2ng00E8p-0Q2nO2S2oO9i205lemmapB0120g00EdS2p!#8d$DQ1GQ1jO5Q1<Q1s!uA,?Q1r!vI'G!u,/qO4S2r!sL,o!sO$!#3K$G!t|$2S2sQ1jO4S2tO2O2Q!#8p&Q1uQ2G!#3W42EQ2KO4S2u!v/-Q2E!s}'x!s}'vQ2AO4S2wO2S2xO2S2yg00GCS2zp-0!s%%i211BpB1121!#:3$H>!s?%!tO$<O4S2{Q1lg00HeS2|Q2Dg00IWS2}!#:e'JJ!s1+K@S2~O3S30Q2DO4S31Q2FQ2xf0O;Q!w7$Q2oO9!vy%Q2p!vV&GQ1NQ1i!vu%2t!vu/2s!vu'N!vu-32O4S33!vu/2s!uv'N!uv&34Q1iO4S35!vu5y!vu,2u!v{0vQ2PO4S36!v{0v!t''y!t''7Q2@O4S38O2S39O2S3:O2S3;Q!v{-!vv+Q!vc$Q!v^$Q31Q2xQ3:!sPCuQ!w''Q30Q2uO4S3<Q2wQ39f0O;!vp<2s!vK$PQ1h!vp%35!vp/3!#<]'P!vp/=O4S3>!vp/34!uk'P!uk'?Q1hO4S3@!vp43;!vp336!vv/37Q2TO4S3A!vv/37!t1'{!t1'BQ2?O4S3CO2S3DO2S3EO2S3FO2S3G!v{H3:Q3F!v{E3<Q39Q3E!sPB36!wM036O4S3HQ38Q3D!wM%!wO<34!w&$QQ1g!wO&@!wO0!#?\'Q!wO/IO4S3J!wO0!#?]'Q!vD'KQ1gO4S3L!wO5G!wO93A!wU0BQ2WO4S3M!wU0B!t7'|!t7'NQ2>O4S3OO2S3PO2S3QO2S3RO2S3SO2S3T!wZIFQ3S!wZIEQ3R!wZE3HQ3DQ3Q!sPCA!x+1AO4S3UQ3CQ3P!x+'!x-=?!wa$SQ1f!x-&L!x-0K!x-'S!x-/VO4S3W!x-0K!vu'S!vu'XQ1fO4S3Y!x-5T!x-?3M!x40NQ2YO4S3Z!x40N!t='~!t='[Q2!~>$\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3b!x9ISQ3a!x9IRQ3`!x9IQQ3_!x9E3UQ3PQ3^!sPCM!xc1MO4S3cQ3OQ3]!xc,!xe=K!x@$TQ1e!xe&Y!xe0!#RN'T!xe/dO4S3e!xe0X!wN'T!wN'fQ1eO4S3g!xe5b!xeE3Z!xk0[Q2^O4S3h!xk0[!tC&20!tC'iQ2<O4S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3q!xpIaQ3p!xpI`Q3o!xpI_Q3n!xpI^Q3m!xpE3cQ3]Q3l!sPCZ!yB1ZO4S3rQ3\Q3k!yB/!yD=X!xw$UQ1d!yD&g!yD0f!yD'U!yD/sO4S3t!yD0f!yD'U!x#'uQ1!yl$v!yD5q!yDK3h!yJ0iQ2`O4S3w!yJ0i!yJ'1!tI'xQ2;O4S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42!yOIpQ41!yOIoQ40!yOInQ3~!yOImQ3}!yOIlQ3|!yOE3rQ3kQ3{!sPCh!yy1hO4S43Q3jQ3z!yy1!y{=f!yV$VQ1c!y{&v!y{0u!y{'V!y{-44O4S45!y{0u!y{'V!xX&46Q1cO4S47!y{442!y{Q3wQ!z%/xQ2!t#$8!z%0x!z%'2!tO'9Q2:O4S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4C!z-H41Q4B!z-H40Q4A!z-I~Q4@!z-I}Q4?!z-I|Q4>!z-I{Q4=!z-E43Q3zQ4<!sPCw!zX1wO4S4DQ3yQ4;!zX3!zZ=u!z5$WQ1b!zZ%47!xv,?Q46Q2!{X$E!zG/46!zG'WO1O1S4FO2S4GQ1bO4S4H!zJ5CQ!zJV48!tX,@Q49Q2fO4S4I!zP/49!zP'3!zP'JQ29O4S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4U!zUIBQ4T!zUIAQ4S!zUH4@Q4R!zUH4?Q4Q!zUH4>Q4P!zUH4=Q4O!zUH4<Q4N!zUE4DQ4;Q4M!sPB48!{#048O4S4VQ4:Q4L!{#5!{%<46!z~$XQ1a!{%&HQ!{%/!#u2%!sH$!#6]+WO4S4X!{<0G!{<'X!yb'YQ1aO4S4Z!{95UQ!{9\4IQ!{?/J!|q&[!{?0JQ!|d%\Q2!v6$]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4h!{:ITQ4g!{:ISQ4f!{:IRQ4e!{:IQQ4d!{:IPQ4c!{:IOQ4b!{:INQ4a!{:IMQ4`!{:E4VQ4LQ4!#M$B4I!{d1IO4S4iQ4KQ4^!{d7!{f=G!{A$YQ1`!{f&!#K0,?Q4!#wu'Y!{f/jO4S4k!{f0Y!{f'Y!{f'lQ1`O4S4m!{f5!{<$!{f_4[Q!{l/\Q2!ta$n!{l0\!#8,&4!ta'oQ27O4S4pO2S4qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|!{{IgQ4{!{{IfQ4z!{{IeQ4y!{{IdQ4x!{{IcQ4w!{{IbQ4v!{{IaQ4u!{{I`Q4t!{{I_Q4s!{{E4iQ4^Q4r!sPC[!|M1[O4S4}Q4]Q4q!|M9!|O=Y!|&$ZQ1_!|O&mQ!|O/l!|O'Z!|O/~!#o9'!|L%l!|L'!#sb$2Q1_O4O2S50!|I3|Q!|Ih4nQ!|O/oQ!#pt1Q4o!|L'!#xv$!#pc&S51O2S52O2S53O2S5!s:$5O2S56O2S57O2S58O2S59O2S5:O2S5;O2S5<O!#P8H4{Q5<!|HIzQ5;!|HIyQ5:!|HIxQ59!|HIwQ58!|HIvQ57!|HIuQ56!|HItQ55!|HIsQ54!|HIrQ53!|HE4}Q4qQ5!x<C4n!|r1nO4Q4pQ51!|o;!|q=l!|L$]!|O+5Q19Q1^g00L0S5=O1Q1:Q5=O1g00L\Q19f!zb$>g00M:S5?Q19!sB$MXS5@g00N<S5A!s;'NgS5Bg00OFS5CQ5Cg00OfS5Dg00PFS5E!$<&$Q1S5F!s1&T!tM$!{c$Gg00R7S5HQ19Q2NO2O3S5Ig00RZS5JQ!sY$!s+'GQ!sM&IO2S5KO3!s6'H!$%u$5LO2S5M!$3]%SAS5NO7g00SaQ!t|&Q5DO2S5Og00TCf0f2g00U5g00UOS5Pg00UoS5QO2g00VOS5RQ!s;$Vif0f2O2Q5QO3dg00WU!u?%X4f1O3O4S5Si224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!wl$!wT$5R!v3$of0!u}$S5TQ1o!s6&IO2Q5LO2O3!y=$5f0f?O1i267__arith!s{$6!sj,>!sj&U!sj&>!vR&V!sm&g00XRS5W!v\$O!s[$<!#4}+Af@!#6r&!$2t&?O2S5XO!$'#-5YO4S5!#@{,AQ1of@Q1pQ1KO1S5[!$%8+EQ1v!sc1\!$$[-Af!$5<'HQ1Mf=O!$'I-5]!sR0!v2%1pQ1MO!zd$^Q2q!sH3Q5^!sI$JO1S5_O2S5`!t0-Jf;!t01a!sf5`Q!s^%bQ3=!sD5b!sD&c!s|-Kf9!s|1d!s^5cQ5[O2S5e!w#-R!v81f!s\5e!s\&g!t<-Lf7!t<1h!s^5g!uz$LO1S5iO2S5jQ3s!sL5j!t+&kQ2!tJ6k!sD&l!tJ04!tJ1m!s^5lQ!tB%nQ4W!#;_'!sA%nQ!y2/HQ1\!|l$!sv-o!$,T>Q1lQ!z66!|4%\!yB4@!{r&pQ!y_6@Q2RO2S5q!yZ6f@Q2VO2S5rQ!y75f@Q2XO2!y36f@Q2]O2Q!xm5f@Q2_O2Q!xQ5f@Q2bO2Q!x35f@Q2eO2!x#6f@Q2gO2!w{6f@Q2iO2Q!w]5f@Q2kO2!wY3f@Q2mO2Q!w>AO2i271zpB0127!#97$Q!#92-Q5>Q!#8y%Q5@!#6q+BQ5C!s%$DQ5E!#7u6R!#8D$sQ!#8?+I!#8%,!$3o'!$6X'S5tO2O3O4Q5NO7Q5OQ5S!#6w$!#6k$!#6b$!#6Z8!x]$u!zF$TQ!sn%!#6S'@O1!#6H/2SQ1oQ2O!sN&Q!#6/$5q!#6/2BfA!#6/2@O2S5!#5J1wO4S5x!s]-Q1ofA!{s0EQ!#6d2y!x2/!sX&2N!|M0Mf>!|M/O4S5z!tk/0Q!$@i0!sl$0!#4p%!$Ew0<!}>1|!s]3Q5{!s^&}Q!$?}0!sD%}!sD&!$FG0:!s|060!s^5~!#3l$61!vf-}!v#062!s\461!s\&3!#4J/8!t<14!s^53!#4J$65Q!$>d0!sD%5!s|&6!}'2!sD%6!sD&7Q4!t$67!t$&8Q!$=?$!sA-8!#5L43!tx19!#5LC!yS5!#5L$!y;&!xe0!sF&RO2S6:!xp7A!#55$6;Q!xV5fAQ2XO2S6<!xU6fA!#58$!x75fA!#58$!ws5fA!#58$!wU5fA!#58$!wQ5fA!#58$!wM5fA!#58$4!st8kO2!wE3fA!#58$!w&AO2!#53tVO2O3S6=!#53,sQ!#E{$!#4lU!ww$>!|A$u!#DA2A!#4l15r!sN$q!sN&!#4l%6;!#4l2CfB!#4l2AO2S6?!}61@O4S6!$4w,CQ1ofB!#4l2!#5I06B!wf/!sX&!#4l3?!#4l16C!sZ5R!#=s%S6!$Bn,C!#Df/J!#Df16E!tK15{!#={1CQ5}!#4V/!#DD06F!u33Q5}!~\&G!vP-O!ui1H!s\46G!s\&I!#4V/!#D\06J!s^5I!#3T%K!#>q1!sD%K!s|&L!|I2!sD%L!sD&MQ!$L10!sD%M!t$&N!#>}%!sA-N!#4V4!#Ct06O!#4VB!y=62IO2Q!x}'!xO%!x80!sL&!{F$PQ!x%3!sC%XO2S6Q!x34!sC%]O2S6RQ!w{5fB!#4B%H!s@7bO2Q!wA5fB!#4B$!w=5fB!#BT%`!s@7iO2!w56fB!#4B%!w11fB!#4B%O!#4B~!#4B6X!#4B$S!#4B+6=!#4B\!w]$T!yR$>!#4B2B!#4B16<!sN$;!#4B1Q!#4B2DfC!#4B2BO2S6U!|z1VO4S6W!s]-Q1ofC!#4B1!#4w2X!wf/!sX&!#4B3@!#4B2Y!sZ5R!#<i%S6Z!sC5V!sw0J!#C%36!#kG,D!#C%3DQ!#Bw/K!#Bw16\!u:3Q5{!~O&]!vW-z!up1^!s\46]!s\&_!#4I/!#C71`!s^5_!#3G%a!#>&1!sD%a!s|&b!|P2!sD%b!sD&c!#L^1!sD%c!t$&d!#>6%!sA-d!#4I45!tx1e!#4IC!yD5!#4I$!y+&!xV%!x?%!wi0!sR&!{S$f!wt4!sC%]O2S6gQ!wd5fCQ2_O2S6hQ!wK5fC!#45%`!s@7e!#B,3!s@'g!#4O3!s@'i!#PY3!s@'k!#B,'!s=0mO2Q!vZA!#45v]!#45$i!#45,S!#45\!wC$j!y>$T!#452C!#452R!sN$Q!#451g!#452EfD!#452CO2S6k!|f1lO4S6!#nt,EQ1ofD!#452!#4j1n!wf/!sX&!#453A!#3<2o!sZ5R!#<H%S6p!sC5!#452!#BJ3q!sZ5X!#BJ'r!v%/!#BJ-K!#BJ2s!uD40!~D&t!v`-F!uy1u!s[3Q6t!s\&v!#4>/!#Bw1w!s^5v!#3<%x!#=~1!sD%x!s|&y!|Y2!sD%y!sD&z!#Kd1!sD%z!t$&{!#>2%!sA-{!#4>46!tx1|!#4>C!yM5!#4>$!y5&!x_%!xH%!wr%!w[0!sX&!{b$}Q!wL6D!#4#%~Q!w45fDQ2bO2S70Q!vq5fD!#4&%H!s@7g!#4D3!s@'i!#OK3!s@'k!#Am'!s=0mO2Q!vFA!#4&v_O2O3S71!#4&,iQ5K!#4&Y_O2S72!y&$j!x-$!#4&,D!#4&2h!sN$g!sN&!#4&&~!#4&2FfE!#4&2DO2S73!|R/O4S7!w1-FQ1ofE!#4#2!#4\075O!sX5!#4#3B!#3-176!sZ5R!#;~%S77!sC5!#4#2!#B/278!sZ5X!#B/&79!sC5]!sw0K!#B/37:!vZ/0Q1!#d+/FQ!#47+HQ1L!#B/17;!v33Q6t!~W%7<!#=J1!sD$7<!#3;$7=!|02!sD%=!sD&>!#J{1!sD%>!t$&?!#=V%!sA-?!#3Y4!#lV07@!#3YB!y#62IO2Q!xg'!x9%!wz%!wL%!w5%!v_0!s^&!{?$A!vj4!sC%bO2S7BQ!vZ5fEQ2eO2S7C!vY6fE!#3E%H!s@7i!#NN3!s@'k!#@}'!s=0mO2Q!v2A!#3Evb!#3E$D!#3E+71!#3E\!vg$E!xn$2!#3E2E!#3E170!z[$~!#3E07B!#3E2GfF!#3E2EO2S7F!#3E2G!sZ-Q1ofF!#3E1!#3w0S7!w}0!sX&!#3E3C!}S3I!sZ5R!#;,%S7J!sC5!#3E2!#A?27K!sZ5X!#A?&7L!sC5!#3E2!#A?27M!sZ5_O2Q2CO4S7N!vw/!#A?-L!#A?17O!v=40!~L&P!#<q1G!x_$P!#30%Q!|92!sD%Q!sD&R!#J<1!sD%R!t$&S!#<z%!sA-S!#3N4!#j607T!#3NC!y05!#3N$!xp&!xB%!x'%!wU%!w>%!vh%!vQ0!sd&!{N$UQ!vB6F!#37%V!vB6fFQ2gO2S7W!vA6fF!#3:%`!s@7k!#@5'!s=0mO2Q!uvA!#3:ve!#3:$X!#3:,D!#u=+2aO1S7YO2S7Z!#3MY!v`$[!xm$EQ7Y!#3M/F!#3M2C!sN$B!sN&!#3M&V!#3M2HfG!#3M2FO2S7\!#3M2]!sZ-Q1ofG!#3M2!#Ir07!x80!sX&!#3M3D!}[3_!sZ5R!#:y%S7`!sC5!#3M2!#@e3a!sZ5X!#@e'b!sC5!#3M2!#@e3c!sZ5_O2Q5YO4S7d!sC5b!sw0L!#@e0S7eO4S7f!wV/!#@h2HQ6t!|D2HQ6v!#II1HQ!#M1'!s6'y!~|0!#h\07g!~|D!x_5!~|%!xG&!wq%!wZ%!w+%!vm%!v?%!v$%!uO0!sj&!{'$h!uZ4!sC%!~e$i!ud4!sC%iO2S7j!un4!sC%k!#?X'!s=0!~h$g!~h~!~h8g!~h%k!~h-X!#>|\!v3$l!~,$[!#>|2G!~U3W!sN$V!#>|1i!~U3IfH!~U3GO2S7m!~U3!$FD,IQ1ofH!~U3!#3//S7o!wc/!sX&!~U4E!|c3p!sZ5R!#:$%S7q!sC5!~U3!#?u3r!sZ5X!#?u's!sC5!~U3!#?u3t!sZ5!~U$wO4S7u!sC5!~U3!#?u/S7vO4S7w!s]5e!#?x'!#~I,I!~r4IQ6t!#Hf1IQ!#L7'!s6'=!~_0!#fr07y!~_D!xi5!~_%!xQ&!w{%!wd%!w6%!vw%!vI%!v2%!uY%!uB0!sp&!{;$z!uM4!sC%!~H${!uW4!sC%kO2S7|!ua1!s@%!~K$y!~K~!~K8i!~K%}!~K-k!~K]!uq$~!}{$l!~K3H!~K3j!sN$i!~K2{!~K3JfI!~K3HO2S80!~K281!sZ-Q1ofI!~K3!~}0S8!#[g/!sX&!~K4F!|Y283!sZ5R!#9O%S8!sw6!~K3!#>s285!sZ5X!#>s&86!sC5!~K3!#>s287!sZ5_O2Q6@O4S88!sC5!~K3!#>s289!sZ5e!#>s&8:!sC5g!~e'8;!x5/0!#H%1JQ!#K;'!s6'Q!~R0!#e-08<!~RC!xp6!~R$!xX'!x&%!wk%!w=%!v~%!vP%!v9%!uc%!uL%!u50!sv&iO2S8=!u@4!sC%kO2S8>!uJ1!s@%mO2S8?Q!u:A!~>wk!~>$8@!~>-}Q!#I:[!uW$A!}n$~!#I:2I!~>3|!sN${!#I:08>!~>3KfJ!~>3IO2S8B!~>3!$0F,KQ1ofJ!~>2!~p1S8D!wi/!sX&!~>4G!{S3E!sZ5R!#9-%S8F!sC5!~>3!#>\28G!sZ5X!#>\&8H!sC5!~>3!#>\28I!sZ5!~>$VO4S8J!sC5!~>3!#>\28K!sZ5e!#>\&8L!sC5g!~[+M!sC5iO2Q7eO4S8!#Si,K!#>B'!sR&!#cu/\!#cu18!$19C!xz6!~H%!xb&!x4%!wu%!wG%!w0%!vZ%!vC%!um%!uV%!u?%!u$0!s|&!{X$P!u31!s@%!~1$QQ!t{AS8R!~4wm!|`%!~1'8@!#=I\mO2Q1oQ8A!#=F2J!~-28?!sN$>!#=F08!$/C3LfK!~-3JO2!~'3S!sW-Q1ofK!~'3!~]0S8!$C,/!sX&!~'4H!{@3U!sZ5R!#8_%S8V!sC5!~'3!#><3W!sZ5X!#><'X!sC5!~'3!#><3Y!sZ5!~'$lO4S8Z!sC5!~'3!#><3[!sZ5e!#><'\!sC5g!~H+]!sC5!~'$vO4S8^!sC5k!#=}'_!xi+!#b[-\!#b[18`!~5D!y+5!~5%!xl&!x>%!x#%!wQ%!w:%!vd%!vM%!uw%!u`%!uI%!u2%!ts,!t#&mO2Q!taA!}p'g00Xn!$hy%2~Q8RO4!{q$P!tl$f0O6i281H!|<$8!s@$=Q7Y!s@%!s;,7z!sU+!s;-h!s;7U!se7A!sP66}!s;7fQ5L!s;4P!s;7:!s;65pQ5t!s;32J!sP4!~Q%nQ1lQ2rQ1lQ33!s+$>!s+$J!s+$!wj$3e!s+$tQ1lQ45!s+$E!s+$!x&$4kQ50!wF;!t1,!x&%?Q5V!$AX1?Q5UQ3!#IB/?Q!$g;$R!$]X3!s@'VO2Q3I!s@7XO2Q3V!s@7]O2Q3d!s@7_!$O+3!s@'b!$O+3!s@'e!$O+'!s@3g!$]X'!s@3iO2Q4j!s@7kO2Q!$y'1f>!#8&%_!#:>@aO2e!sF=!xU$!sz%f>g00Y\f=f<f;f:f9f8f7f6f5f4f3f2f1f0O>O4Q!sx$i292b5!|M$9i2:2nx!s2$:i2;2b!#:$$;i2<2dc!s2$<i2=2l!s2%=i2>2b3!s2$>i2?3win!s3$?i2@3b2'!s3$@i2A5whave!s5$Ai2B2b!}f%Bi2C5wbits!s5$Ci2D2b!$nJ$Di2E4mod!s[%Ei2F4strm!s4$Fi2G1S!s1$Gi2H1!s<%Ho").
Qed.

  Lemma zs_cells_split : forall m A z0 state za zf opq z1,
    rw_cells psegs m A (zs_cells z0 state za zf opq z1) <->
    rw_cells psegs m A [CB 56 z0] /\ rw_cells psegs m (A + 56) [C8 (Z_to_bv 64 state)]
    /\ rw_cells psegs m (A + 64) [C8 (Z_to_bv 64 za)] /\ rw_cells psegs m (A + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegs m (A + 80) [C8 (Z_to_bv 64 opq)] /\ rw_cells psegs m (A + 88) [CB 24 z1].
  Proof.
    intros. unfold zs_cells. rewrite !rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (A + 56 + 8) with (A + 64) by lia. replace (A + 64 + 8) with (A + 72) by lia.
    replace (A + 72 + 8) with (A + 80) by lia. replace (A + 80 + 8) with (A + 88) by lia.
    reflexivity.
  Qed.

  (** a fact the stepper must not see (it would compute a big cell's size in unary and drop it): carried by hand *)
  Definition hide (P : Prop) : Prop := P.

  (** inflateStateCheck's mode test: addw mode, -16212 (lw sign-extends; 0 <= mode < 2^31) *)
  Lemma swrap_mode : forall mode, 0 <= mode < 2^31 -> bv_swrap 32 (mode + 18446744073709535404) = mode - 16212.
  Proof.
    intros mode H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    ZBridge.mlia.
  Qed.

  Lemma mode_ltu : forall mode, 0 <= mode < 2^31 ->
    bv_ltu (Z_to_bv 64 (mode - 16212)) (Z_to_bv 64 (-32)) = ((mode <? 16180) || (16211 <? mode)).
  Proof.
    intros mode H. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2^64).
    destruct (Z.ltb_spec mode 16180), (Z.ltb_spec 16211 mode); cbn [orb]; apply Z.ltb_lt || apply Z.ltb_ge; ZBridge.mlia.
  Qed.

  Lemma m32_small : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
  Proof.
    intros x H. unfold DslBytes.m32. change DslBytes.ones32 with (Z.ones 32). rewrite Z.land_ones by lia.
    apply Z.mod_small; lia.
  Qed.

  Lemma sd_alloc_n_selfx : forall (d : DS) x, sd_alloc_n d x = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d x)).
  Proof. intros [] x; reflexivity. Qed.
  Lemma d_alloc_n_sd : forall (d : DS) x, d_alloc_n (sd_alloc_n d x) = x.
  Proof. intros [] x; reflexivity. Qed.

  Lemma is_cells_size : forall strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5,
    Z.of_nat (cells_size (is_cells strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)) = 7176.
  Proof. reflexivity. Qed.
  Lemma zs_cells_size : forall z0 state za zf opq z1, Z.of_nat (cells_size (zs_cells z0 state za zf opq z1)) = 112.
  Proof. reflexivity. Qed.

  (** whole-region transports, the size given (never computed in unary) *)
  Lemma rw_cells_transport_n : forall W (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' -> disjoint_from W A n -> rw_cells psegs m' A cs.
  Proof. intros W m m' A cs n E H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite E. exact D. Qed.
  Lemma rpres_rw_cells_n : forall LB SP X (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rpres LB SP X m m' -> rw_cells psegs m A cs -> rclient_range LB SP A n -> (forall a, A <= a < A + n -> ~ X a) ->
    rw_cells psegs m' A cs.
  Proof. intros LB SP X m m' A cs n E HP H R NX. eapply rpres_rw_cells; [exact HP| exact H| rewrite E; exact R| rewrite E; exact NX]. Qed.

  (** the D-monad's bind with the continuation as the post (continuation-passing) *)
  Lemma implMD_bind_cps : forall {A B} (mm : MDZ A) (k : A -> MDZ B) d s Q ms,
    implM psegs (mm d) s (fun pr s' ms' => implM psegs (k (fst pr) (snd pr)) s' Q ms') ms -> implM psegs (bindD mm k d) s Q ms.
  Proof. intros A B mm k d s Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.
  Lemma implM_modify_seq : forall {B} (f : DS -> DS) (X : unit -> MDZ B) d s Q ms,
    implM psegs (X tt (f d)) s Q ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B f X d s Q ms H. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.

  (** a client range for a stack pointer is one for any lower stack pointer *)
  Lemma rclient_range_mono : forall LB SP SP' A n, SP' <= SP -> rclient_range LB SP A n -> rclient_range LB SP' A n.
  Proof. intros LB SP SP' A n HS [H|[H|H]]; [left; lia| right; left; exact H| right; right; exact H]. Qed.

  (* u0 CUT: lines 200 to 241 of the source stood here (42 lines): lencode_step and its comment: it cites CHANGED code of inflateCopy (+ 0x188, + 0x1d8); to be proved anew for the original *)

  (* u0 CUT: lines 243 to 281 of the source stood here (39 lines): distcode_step and its comment: it cites CHANGED code of inflateCopy (+ 0x1d8, + 0x230); to be proved anew for the original *)

  (*                  , FOR THE ORIGINAL inflateCopy (a labelled trial): the issued law of distcode (ZiCopyU's
     rebase_issued_dist), by lencode's side of the source's codes[] *)
  Lemma issued_dist_in : forall S NB lp dp, in_codes S lp ->
    rebase_issued_dist S NB lp dp = NB + IS_CODES + (dp - codes_lo S).
  Proof.
    intros S NB lp dp [H1 H2]. unfold rebase_issued_dist.
    rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.leb_le _ _) H2). reflexivity.
  Qed.

  Lemma issued_dist_out : forall S NB lp dp, ~ in_codes S lp -> rebase_issued_dist S NB lp dp = dp.
  Proof.
    intros S NB lp dp H. unfold rebase_issued_dist, in_codes in *.
    destruct (Z.leb_spec (codes_lo S) lp); destruct (Z.leb_spec lp (codes_last S)); cbn; try reflexivity. lia.
  Qed.

  (**                  , read off the ORIGINAL 1.4 UBSan image (                                             ,
      inflateCopy =        ): the ISSUED rebase of lencode and distcode, + 0x188 (       ) .. + 0x1f8 (       ): ONE
      range test, lencode's; under it lencode := the copy's codes + (lencode - codes) and distcode := the copy's
      codes + (distcode - codes), the source's distcode read from S + 128. UBSan's guard on the distcode sum (`srl
      a5,a4,2 ; li a7,1444 ; bltu a7,a5,<unimp>`) traps unless codes <= distcode < codes + 4 * (ENOUGH + 1): THE
      PREMISE [NT]. s0 = the copy NS, s1 = the source state S, a1 = NS + 1384, a2 = S + 1384, a3 = lencode, s4 =
      8192; scratch a3 .. a7. In the place of the patched text's lencode_step and distcode_step. *)
  Lemma lendist_step : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a0 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (S NS lc dc : Z),
    0 < S -> S + 7176 <= 2^47 -> 0 < NS -> NS + 7176 <= 2^47 -> 0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
    (NS + 7176 <= S \/ S + 7176 <= NS) ->
    (in_codes S lc -> codes_lo S <= dc < codes_lo S + CODE_SIZE * (ENOUGH + 1)) ->
    rw_cells psegs m (S + 128) [C8 (Z_to_bv 64 dc)] ->
    rw_cells psegs m (NS + 120) [C8 (Z_to_bv 64 lc)] -> rw_cells psegs m (NS + 128) [C8 (Z_to_bv 64 dc)] ->
    mem_inv psegs m ->
    (forall a3' a4' a5' a6' a7' m', munch [(NS + 120, NS + 136)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (NS + 120) [C8 (Z_to_bv 64 (rebase S NS lc))] ->
       rw_cells psegs m' (NS + 128) [C8 (Z_to_bv 64 (rebase_issued_dist S NS lc dc))] ->
       evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 (NS + 1384)) (Z_to_bv 64 (S + 1384))
                  a3' a4' a5' a6' a7' s2 s3 (Z_to_bv 64 8192) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x1f8))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 (NS + 1384)) (Z_to_bv 64 (S + 1384))
               (Z_to_bv 64 lc) a4 a5 a6 a7 s2 s3 (Z_to_bv 64 8192) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x188))) fc None m (seg_rom psegs)).
  Proof.
    intros until dc. intros S0 SH N0 NH LC0 DC0 DJ NT SD CL CD MI K.
    pose proof (munch_refl [(NS + 120, NS + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bltu a3,a2,+ 0x1f8 *)
    zstep.
    destruct (Z_lt_le_dec lc (S + 1384)) as [L1|L1].
    - bt BB1.
      assert (NI : ~ in_codes S lc)
        by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
      eapply K; [exact MU| exact WM| exact MI| |].
      + rewrite (rebase_out S NS lc) by exact NI. exact CL.
      + rewrite (issued_dist_out S NS lc dc) by exact NI. exact CD.
    - (* lui ; addw ; bltu <trap> *)
      bf BB1. zstep. zstep. zstep. bf BB2.
      (* addw a4,s4,-1032 (s4 = 8192) ; add ; li ; bgeu <trap> *)
      zstep. zstep. zstep. zstep. bf BB3.
      (* lui ; addw ; add ; bltu a4,a3,+ 0x1f8 *)
      zstep. zstep. zstep. zstep.
      destruct (Z_lt_le_dec (S + 7156) lc) as [L2|L2].
      + bt BB4.
        assert (NI : ~ in_codes S lc)
          by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
        eapply K; [exact MU| exact WM| exact MI| |].
        * rewrite (rebase_out S NS lc) by exact NI. exact CL.
        * rewrite (issued_dist_out S NS lc dc) by exact NI. exact CD.
      + bf BB4.
        assert (IC : in_codes S lc)
          by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
        (* the no-trap premise, in numbers *)
        assert (DB : S + 1384 <= dc < S + 1384 + 5780).
        { specialize (NT IC). unfold codes_lo, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS in NT.
          cbn in NT. lia. }
        (* sub ; srl ; li ; bltu <trap> *)
        zstep. zstep. zstep. zstep.
        rewrite Z.shiftr_div_pow2 by lia.
        br_f_by BB5 ltac:(ZBridge.mlia). try clear BB5.
        (* not ; bltu <trap> *)
        zstep. rewrite (ZBridge.zb_lxor_ones (NS + 1384)) by lia. zstep. bf BB6.
        (* ld a5,128(s1) ; add a6,a1,a4 ; sub a4,a5,a2 ; srl a5,a4,2 ; li a7,1444 ; sd a6,120(s0) ; bltu a7,a5,<trap> *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite ?Z.shiftr_div_pow2 by lia.
        br_f_by BB7 ltac:(ZBridge.mlia). try clear BB7.
        (* bltu a3,a4,<trap> *)
        zstep. bf BB8.
        (* add a4,a1,a4 ; sd a4,128(s0) *)
        zstep. zstep.
        eapply K; [exact MU| exact WM| exact MI| |].
        * rewrite (rebase_in S NS lc) by exact IC. unfold codes_lo, IS_CODES. exact CL.
        * rewrite (issued_dist_in S NS lc dc) by exact IC. unfold codes_lo, IS_CODES. exact CD.
  Qed.

  (** memcpy_spec with Z arguments and the post handed to a continuation *)
  Lemma memcpy_Z : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (D Sr n : Z) (src junk : list byte),
    0 <= D -> D + n <= 2^64 -> 0 <= Sr -> Sr + n <= 2^64 -> 0 < n < 2^64 ->
    bytes_at psegs m Sr src -> length src = Z.to_nat n -> rw_cells psegs m D [CB (Z.to_nat n) junk] ->
    (Sr + n <= D \/ D + n <= Sr) -> mem_inv psegs m ->
    (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' D [CB (Z.to_nat n) src] -> bytes_at psegs m' Sr src ->
       evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
  Proof.
    intros until junk. intros D0 DH S0 SH N0 SRC LEN DST SEP MI K.
    eapply evt_cut.
    { eapply DU.F_memcpy.memcpy_spec with (src := src) (junk := junk);
        rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
    cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC & SB).
    subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) in * by lia.
    eapply K; eassumption.
  Qed.

  Lemma rw_cells_wf : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_wf cs.
  Proof. intros m A cs [[W _] _]. exact W. Qed.

  Lemma sll_wbits : forall w, 0 <= w <= 15 -> Z.shiftl 1 (Z.land w 63) = 2^w.
  Proof.
    intros w H. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
    apply Z.shiftl_1_l.
  Qed.

  (** the model's window request: shl32 1 wbits *)
  Lemma shl32_pow : forall w, 0 <= w <= 15 -> shl32 1 w = 2^w.
  Proof.
    intros w H. unfold shl32, wrap32. rewrite Z.shiftl_1_l. change 4294967295 with (Z.ones 32).
    rewrite Z.land_ones by lia. apply Z.mod_small.
    assert (2^w <= 2^15) by (apply Z.pow_le_mono_r; lia). assert (0 < 2^w) by (apply Z.pow_pos_nonneg; lia). lia.
  Qed.

  (** the window request in a1: sllw 1, wbits (32-bit shift, sign-extended) *)
  Lemma sllw_pow : forall w, 0 <= w <= 15 -> bv_swrap 32 (Z.shiftl 1 (w mod 32)) = 2^w.
  Proof.
    intros w H. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
    assert (2^w <= 2^15) by (apply Z.pow_le_mono_r; lia). assert (0 < 2^w) by (apply Z.pow_pos_nonneg; lia).
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    rewrite Z.mod_small by lia. lia.
  Qed.

  Lemma zx32_small : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
  Proof. intros x H. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

  Lemma cb_size : forall n bs, 0 <= n -> Z.of_nat (cells_size [CB (Z.to_nat n) bs]) = n.
  Proof. intros n bs H. cbn [cells_size csize]. rewrite Nat.add_0_r. apply Z2Nat.id. exact H. Qed.

  Lemma sub_fp_in : forall W lo hi, In (lo, hi) W -> sub_fp [(lo, hi)] W.
  Proof.
    intros W lo hi HI x Hx. cbn. split; [| exact I].
    induction W as [|[l h] W IH]; [destruct HI|]. cbn in Hx. destruct Hx as [H1 H2].
    destruct HI as [E|HI]; [inversion E; subst; exact H1| apply IH; assumption].
  Qed.

  Lemma recast_CB : forall (m : mem) A n bs cs, rw_cells psegs m A [CB n bs] -> cells_wf cs -> bs = cells_bytes cs ->
    cells_size cs = n -> rw_cells psegs m A cs.
  Proof.
    intros m A n bs cs H W E Sz. eapply rw_cells_recast; [exact H| exact W| |].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. symmetry. exact E.
    - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Sz.
  Qed.

  (** a block that just joined the heap lies apart from every client range of the old heap (stack, image statics, old
      blocks) *)
  Lemma fresh_apart : forall st LB (m : mem) q A n SP R k, RHEAP st ((q, A, n) :: LB) m -> rclient_range LB SP R k ->
    0 <= k -> ATOP <= SP -> (A + n <= R \/ R + k <= A).
  Proof.
    intros st LB m q A n SP R k HP HR K0 AS.
    pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, n) HP (or_introl eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *.
    destruct HR as [H|[H|(b & Hb & H1 & H2)]].
    - left; lia.
    - destruct H as (H1 & H2 & _). lia.
    - pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. cbn [map] in ND.
      apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : blk_id (q, A, n) <> blk_id b) by (intros E; apply NI; rewrite E; apply in_map; exact Hb).
      pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn [blk_addr blk_size fst snd] in DJ. lia.
  Qed.

  (** a client range may be written without breaking the heap (RHEAP_frame_proof's side condition) *)
  Lemma rclient_range_wok : forall LB SP A n, ATOP <= SP -> 0 <= n -> rclient_range LB SP A n -> rclient_write_ok LB (A, A + n).
  Proof.
    intros LB SP A n AS N0 [H|[H|(b & Hb & H1 & H2)]]; unfold rclient_write_ok; cbn [fst snd].
    - left; lia.
    - right; left. destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat split; lia.
    - right; right. exists b. split; [exact Hb| lia].
  Qed.

  (** a client range misses musl's errno and auxv cells *)
  Lemma rclient_range_statics : forall st LB (m : mem) SP A n, RHEAP st LB m -> rclient_range LB SP A n -> 0 <= n -> ATOP <= SP ->
    (A + n <= RERRNO \/ RERRNO + 4 <= A) /\ (A + n <= RAUXV_CELL \/ RAUXV_CELL + 8 <= A).
  Proof.
    intros st LB m SP A n HP HR N0 AS. pose proof (@ATOP_lo rc) as AL.
    destruct HR as [H|[H|(b & Hb & H1 & H2)]]; unfold RERRNO, RAUXV_CELL, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
    - split; right; lia.
    - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). split; lia.
    - pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). split; lia.
  Qed.

  (** a fresh block holds no client address of the old heap *)
  Lemma fresh_apart_addr : forall st LB (m : mem) q A n SP a, RHEAP st ((q, A, n) :: LB) m -> rclient_addr LB SP a ->
    ATOP <= SP -> ~ (A <= a < A + n).
  Proof.
    intros st LB m q A n SP a HP HC AS.
    pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, n) HP (or_introl eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *.
    destruct HC as [H|[[H1 H2]|(b & Hb & Hr)]].
    - lia.
    - lia.
    - pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. cbn [map] in ND.
      apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : blk_id (q, A, n) <> blk_id b) by (intros E; apply NI; rewrite E; apply in_map; exact Hb).
      pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn [blk_addr blk_size fst snd] in DJ. lia.
  Qed.

  Lemma sd_blocks_sd_blocks : forall (d : DS) X Y, sd_blocks (sd_blocks d X) Y = sd_blocks d Y.
  Proof. intros [] X Y; reflexivity. Qed.
  Lemma d_blocks_sd : forall (d : DS) X, d_blocks (sd_blocks d X) = X.
  Proof. intros [] X; reflexivity. Qed.

  Lemma rclient_range_cons : forall b LB SP A n, rclient_range LB SP A n -> rclient_range (b :: LB) SP A n.
  Proof.
    intros b LB SP A n [H|[H|(b' & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
    right; right. exists b'. split; [right; exact Hb| split; assumption].
  Qed.
  Lemma rclient_addr_cons : forall b LB SP a, rclient_addr LB SP a -> rclient_addr (b :: LB) SP a.
  Proof.
    intros b LB SP a [H|[H|(b' & Hb & H1)]]; [left; exact H| right; left; exact H|].
    right; right. exists b'. split; [right; exact Hb| exact H1].
  Qed.

  (** freeing the head block of a heap list whose ids are distinct (bptr_eqb / stdpp filter, as in HookUProof) *)
  Lemma bptr_eqb_true' : forall p q, bptr_eqb p q = true -> p = q.
  Proof.
    intros [[r o] z] [[r' o'] z'] H. unfold bptr_eqb, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Malloc.aptr_eqb in H. cbn in H.
    apply andb_true_iff in H. destruct H as [H1 H2]. apply andb_true_iff in H1. destruct H1 as [H0 H1].
    apply N.eqb_eq in H0. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
  Qed.
  Lemma bptr_eqb_self' : forall p, bptr_eqb p p = true.
  Proof. intros [[r o] z]. unfold bptr_eqb, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.
  Lemma lb_remove_keep' : forall p b L, blk_id b <> p -> lb_remove p (b :: L) = b :: lb_remove p L.
  Proof.
    intros p b L NE. unfold lb_remove. rewrite stdpp.list_basics.list.filter_cons_True; [reflexivity|].
    cbv beta. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_true' in E; contradiction| exact I].
  Qed.
  Lemma lb_remove_notin'' : forall p L, ~ In p (map blk_id L) -> lb_remove p L = L.
  Proof.
    intros p L. induction L as [|b L IH]; intros H; [reflexivity|].
    cbn [map In] in H. rewrite lb_remove_keep' by (intros E; apply H; left; exact E).
    rewrite IH; [reflexivity| intros H'; apply H; right; exact H'].
  Qed.
  Lemma lb_remove_head' : forall b L, List.NoDup (map blk_id (b :: L)) -> lb_remove (blk_id b) (b :: L) = L.
  Proof.
    intros b L ND. cbn [map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
    unfold lb_remove. rewrite stdpp.list_basics.list.filter_cons_False.
    - fold (lb_remove (blk_id b) L). apply lb_remove_notin''. exact NI.
    - cbv beta. rewrite bptr_eqb_self'. cbn [negb Is_true]. intros [].
  Qed.

  (** two ranges with no common point are apart *)
  Lemma apart_of_pointwise : forall A n B k, 0 < n -> 0 < k ->
    (forall a, A <= a < A + n -> ~ (B <= a < B + k)) -> A + n <= B \/ B + k <= A.
  Proof.
    intros A n B k N K H. destruct (Z_le_dec (A + n) B) as [L|L]; [left; exact L|].
    destruct (Z_le_dec (B + k) A) as [L2|L2]; [right; exact L2|].
    exfalso. apply (H (Z.max A B)); lia.
  Qed.

  Lemma rclient_write_ok_cons : forall b LB iv, rclient_write_ok LB iv -> rclient_write_ok (b :: LB) iv.
  Proof.
    intros b LB iv [H|[H|(b' & Hb & H1)]]; [left; exact H| right; left; exact H|].
    right; right. exists b'. split; [right; exact Hb| exact H1].
  Qed.

  (** rpres from a munch whose windows miss every client address outside X *)
  Lemma rpres_of_munch' : forall LB SP (X : Z -> Prop) W (m m' : mem),
    munch W m m' -> wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ X a -> outside W a) -> rpres LB SP X m m'.
  Proof.
    intros LB SP X W m m' MU WM H a Ha HC HX. split.
    - apply MU. rewrite wa_unsigned by lia. apply H; assumption.
    - intros W0. apply WM. exact W0.
  Qed.

  (** the walk's write set: dest, the new state, the new window (empty when there is none) *)
  Definition wlen (W wbits : Z) : Z := if W =? 0 then 0 else 2^wbits.
  Definition WALL (dst NS W wbits : Z) : list (Z * Z) := [(dst, dst + 112); (NS, NS + 7176); (W, W + wlen W wbits)].

  (* u0 CUT: lines 486 to 727 of the source stood here (242 lines): copy_tail and its comment: its proof calls lencode_step and distcode_step; it comes back with them *)

End L.
