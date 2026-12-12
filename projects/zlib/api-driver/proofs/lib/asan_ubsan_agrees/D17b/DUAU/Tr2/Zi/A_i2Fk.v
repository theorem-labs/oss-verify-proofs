(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_i2Fk.v (mmap-port (               ),           ; ZI-12, unit-d's twelve): the both
   RE-WALK of DUA/Zi/A_i2Fk.v, the kit of the walks of inflateInit2_ (Both/DUA/Zi/A_i2Stmt, laid         ) on the
   both image (       , B l.112663-      ). The both inflateInit2_ clears the WHOLE state with __asan_memset(S, 0,
   7176) (`jal` at + 0x14c, B l.112747) and then makes only two stores into it (state->strm at S, mode at S + 8)
   before it calls inflateReset2: so the kit holds the zeroed grant cut into the pieces of ai2_zstate (no store of
   the windowBits reading here: that is inflateReset2's), and nshz_al with its side conditions as premises. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_i2Fk () := KReplay.lz_vm "##:FI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b4DUAU6DAUImg5psegsK!uQ;4list02I!u1_5Cells4cell00K!spk5C!u&13Nat;of_num_uint!uI26!wW%4uint01!sC27Decimal!sD%9!sD@3!sD@8!sD@1!u&,5Lists7ListDef6repeatC!{S@7Z_to_bv!{V>Z!uQ4!x931!zD`7InitMem?!zG'_recastC<!zNd3Tr22Zi6A_i2Fk<ai2_zpiecesB!uI25Logic3and01I!sA72eq!}B/!u~23nat00C!~'<lengthK!se@2!sEA!te9!u$$0!sA84True00C46Std!y4+4List=!y1%_!te8!sd/!xHa!|i%8!xC%wfC!t678eq_ind_rI!yzA!v{=3appK!wy;1!uu79app_nil_r!uUf;!uU%bytes!suf:!su%size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the zeroed state as the pieces the two set-up stores replace: state->strm's 8 bytes, mode's 4, then ai2_zstate's
    zero pieces (every piece below 5000 bytes: a larger nat literal is opaque to lia, and the stepper needs each
    piece's size) *)
Definition ai2_zpiecesB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 40; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 96; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 640; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 576;
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 2888; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 2888; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 16].

Lemma i2_zpiecesB : forall (m : mem) S,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 7176 (repeat (Z_to_bv 8 0) 7176)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S ai2_zpiecesB.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_i2Fk ()) [] "#%0Xp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1O1g002;Q10Q11Q13O1S14O1S15O1pB1000g002]g003;g004FS16f1f0g005VS17g0066S18g007@S19g008Jg008ig009FS1:g009dQ!s-$:Bg00:`!tJ,O1S1;g00;>S1<Q15g00;]Q14g00<CO2S1=Q1;O3S1>O2g00<aS1?Q18O1O3S1@O4g00=AQ16f2f1Q1@g00>VS1A!tm$@4S1Bg00@OS1Cg00@iS1Dg00AHS1EQ15Q!t@$Q1=g00AhS1FQ!s%7g00BG!t{,!s1-HO3S1IO2Q1HO3g00BfS1JQ1CQ1DQ!t/1Q1GO3S1KO2!s0&LQ1JQ!s+6!sb8F!s%~1FQ1H!wU/!uQ%M!s93!s$CS1NO3S1OO2Q!s0%P!uR~!uRN!s%kN!uyE!s$qS1QO3S1RO2Q!s0%S!vc~!vc~!vc/!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%'Q!#:MD!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$3S1T!sKE!s$~!tQ$UO3S1VO2Q!s0%W!#FN<TO3S1XO2!s0&Y!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%pU!#u#D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$aS1ZO3S1[O2Q!s0%\Q1JQ!s+&!$OA7MO3S1]O2!s0&^g00CAS1_O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2S1kO2g00C]S1l!t4'HO3Q1BQ1LQ1kQ!s=,GO3S1m!s@'jQ!s2,i!s2-h!s2'PQ1g!sd-N!s{,f!sU-e!s2'SQ1d!sU-Q!sU&WQ1c!s=-U!s=&YQ1b!s=-T!s=&\Q1a!s=-!vs$n!s@'`Q!s2&^Q1_!sL-MO3g00D?O4!s$=g00D[S1oQ17Q18Q19Q1HQ!${-$!s7+GQ1KO2S1p!s:'!s/>9Q1NQ!$xh$!sI>QQ!$uB$!s7+UQ!$V'$!s7+TQ!$Uj$!s7+ZQ1[O2S1q!s:'q!sC-MQ!yS%!$~l&!s$=S1rO1eQ1oQ1AO1eg00EgS1sg00FEQ15O1S1tQ1]Q1t!zh$tg00FeS1u!vr$IQ!s/&K!s/FO!sA=R!s/'V!s/'X!s/'[!s/+f0!u<=!sK'>!ui$!u+$vO3S1wO3i201lpB0120Q1s!u>$>!uD+Q!u?~!u?<Q1]!u@=f0O3!t|%g00GBS1x!u%%O2Q1wg00G\S1y!ub%O2O6!s{']Q1vO3Q!sA&]!sA%!wv&H:S1zQ1rO1Q1zQ1@O1S1{O3e!uy'z!xi$Q!s:&xQ1Dg00II!sP$O2O9i211H!tb$1i221S!s1$2i231m!s1$3o").
Qed.

(** nshz_al with its side conditions as premises, in the form the walks hold them (0 < P and P mod 8 = 0 from the
    geometry; the two conditions on the length by computation) *)
Lemma nshz_al8 : forall P len, 0 < P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len P0 P8 L8 L0. apply nshz_al; [exact P8 | apply Z.lt_le_incl; exact P0 | exact L8 | exact L0].
Qed.

(** the state's cells as its 168-byte head and its 7008-byte zero tail (lens, work, codes, sane ..). The two set-up
    stores touch the head only, and a large cell in a hypothesis the stepper carries costs each store tens of seconds
    (the ASan kit's note), so the walk carries the head, keeps the tail aside at the entry memory, and glues the two
    at the end (the ASan kit's lemmas, kept) *)
Definition ai2_tail : list cell := [ai2_z 640; ai2_z 576; ai2_z 2888; ai2_z 2888; ai2_z 16].

Lemma i2_tail_size : Z.of_nat (cells_size ai2_tail) = 7008.
Proof. reflexivity. Qed.

Lemma i2_tail_cut : forall (m : mem) S hd, rw_cells psegs m S (hd ++ ai2_tail) -> cells_size hd = 168%nat ->
  rw_cells psegs m S hd /\ rw_cells psegs m (S + 168) ai2_tail.
Proof.
  intros m S hd H E. apply Startup_kit.rw_cells_app in H. rewrite E in H. exact H.
Qed.

Lemma i2_tail_glue : forall (m : mem) S hd, rw_cells psegs m S hd -> rw_cells psegs m (S + 168) ai2_tail ->
  cells_size hd = 168%nat -> rw_cells psegs m S (hd ++ ai2_tail).
Proof.
  intros m S hd H1 H2 E. apply Startup_kit.rw_cells_app. rewrite E. split; [exact H1| exact H2].
Qed.

(** the tail at a later memory, across a store W that misses it *)
Lemma i2_tail_keep : forall (W : list ivl) (m m' : mem) S, rw_cells psegs m (S + 168) ai2_tail ->
  munch W m m' -> wmono psegs m m' -> disjoint_from W (S + 168) 7008 -> rw_cells psegs m' (S + 168) ai2_tail.
Proof.
  intros W m m' S H MU WM DJ. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  rewrite i2_tail_size. exact DJ.
Qed.
