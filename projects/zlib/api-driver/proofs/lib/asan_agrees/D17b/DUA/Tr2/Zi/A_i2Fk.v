(*                    ONE PART of DUA/Zi/A_i2F.v          (the walks of inflateInit2_ on the dsl ASan image), cut
   out by                    with no proof line changed, so that the parts build in parallel and none sits
   near the box's per-text cap (the whole text: 462 s in the twin, the cap's 1200 s on the box in round m68).
   THIS PART: the kit: the grant's splits and the zeroed state's pieces and tail. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.   (* amsR, shz0_transport, win_nshzG, .. (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_iinitStmt A_irStmt A_ir2Stmt A_ir2F A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_i2Fk () := KReplay.lz_vm "##<gI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sF45Logic2eq!s`>3nat00C!tg<lengthK!se@2!sEA1C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib4Step8rw_cellsC:!skT4D17b3DUA5DAImg5psegsK!vbA2I!t{Y5Cells4cell00K!sje5!tvB1C56Stdlib6ZArith6BinInt1Z3add!{7>Z02!x\23Nat;of_num_uint!tH26!sh%4uint01!sC27Decimal!sD%9!sD@3!sD@8!sD@:!sD@1!uH,5Lists7ListDef6repeatC!~a@7Z_to_bv!vS@1I4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!}Q;3and!}3>3app!xU<6of_natC!z%_:!|h$_size!snV6Common;Startup_kit<!}d'_appK!ui<!~p[7InitMem?!t5+recastC<!~z]3Tr22Zi6A_i2Fk;ai2_pieces!wy94True00C4!w]&!z-%4List=!z'%_!#617!sd/1!w{`8!up%wfC!t078eq_ind_r!tN82eq01!u279app_nil_r!tj`;!tj%bytes".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
Local Ltac trc H MUc WMc :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs) by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc| disj]);
      clear H; rename H' into H
    end
  end.

(** the shared epilogue from [a1115]: mv a0,a4 ; the 13 restores ; add sp,sp,112 ; ret *)
Local Ltac i2_ret FR ST sp := zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done.

(** zlib 1.4: the grant before the memset: strm's 8 bytes and the 7168 bytes the memset clears *)
Lemma i2_grant_split : forall (m : mem) S body, length body = 7176%nat ->
  rw_cells psegs m S [CB 7176 body] ->
  rw_cells psegs m S [CB 8 (firstn 8 body)] /\ rw_cells psegs m (S + 8) [CB 7168 (skipn 8 body)].
Proof.
  intros m S body L H.
  assert (H2 : rw_cells psegs m S ([CB 8 (firstn 8 body)] ++ [CB 7168 (skipn 8 body)])).
  { eapply InitMem.rw_cells_recast; [exact H| | |].
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, L.
      split; [reflexivity|]. split; [reflexivity| exact I].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
    - reflexivity. }
  apply Startup_kit.rw_cells_app in H2. exact H2.
Qed.

(** the grant after the memset as the pieces the set-up stores replace: the first 8 bytes (state->strm's), then zeros
    cut at 12, 16, 20, 24, 64, 68, 72, 168, 808, 1384, 4272, 7160 (every piece below 5000 bytes: a larger nat
    literal is opaque to lia, and the stepper would drop the cells at the first store) *)
Definition ai2_pieces0 (b8 : list byte) : list cell :=
  [CB 8 b8; ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 40; ai2_z 4; ai2_z 4; ai2_z 96; ai2_z 640; ai2_z 576;
   ai2_z 2888; ai2_z 2888; ai2_z 16].

Lemma i2_zpieces : forall (m : mem) S (b8 : list byte), length b8 = 8%nat ->
  rw_cells psegs m S [CB 8 b8] -> rw_cells psegs m (S + 8) [CB 7168 (repeat (Z_to_bv 8 0) 7168)] ->
  rw_cells psegs m S (ai2_pieces0 b8).
Proof.
  ltac2:(KReplay.run1z (kr_t_A_i2Fk ()) [] "#%8jp%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1O1g002;Q10Q11Q13O1S14O1S15O1pB1!t$$6g002]S17g003;S18Q15O1S19g003[S1:g0045S1;g004TS1<Q15f0O2g0054S1=Q!s%7g005S!tR'S1>!s1,?O3g0062S1@g0077S1Af3f2g008?S1Bg008_S1Cg009cS1DQ1?f1!t;$:gS1EQ1CO1O3O4Q1@Q1Af4g00;GS1Ff3g00;d!uZ$O2Q1BQ1CQ1Dg00<Bg00<ag00=>g00=\g00>:g00>Xg00?6!vJ,O1S1Gg00?TS1HQ15g00@3Q14g00@YO2S1IQ1GO3S1JO2Q!tZ+S1KO4Q18g00A7S1LO1Q16Q17Q18!sH$!s-'g00B6S1MQ1@f4!ui&BQS1NQ1Cf1f0!uL%!sE$5!sG%!u\$f5f4Q!uV&BnS1Og00CNS1Pf2!u&$2f1O4O2S1Q!x?%Q!t0-f1!si%4f3Q1Ff2Q1OQ1Pf!uc%2f0O4O2!t>+Q!tX%2f!v~$!y4'RQ1QQ1@f6!tV%!sI$3f2!sI,g00DV!t='f0O5f0n20010!s#$12!s-%0i203cs2pB0120i213cs1!s3$1i221A!s1$2i231m!s1$3i244segs!s4$4!vb$!vx<Q1RpB1120!s+$1!s+$2!s+$3!s+$4f0Q1Af6f5!y-+Q1?f!vT$S!x7/TQ1Kg00EiS1U!yw&!s[$T!z-+6Q1Ff5!vf%Q1T!vg%Q1KO4!w4%O6i251HpB2125!sZ&!vW+!tL03!yZ/Q1KO3O4g00FD!tD+!sY%T!sB$S1Vg00GSS1Wf4O1f0Q1UQ1:Q1;Q!}G%!x8$?O3!xm$!s>,Q!{/$Q1IQ1>O3S1XO2!s0&Y!sP$!s+5!sb8=!s%~1=Q1?!};/!}?%Z!s93!s$CS1[O3S1\O2Q!s0%]!uR~!uRN!s%k[!uyE!s$qS1^O3S1_O2Q!s0%`!vc~!vc~!vc/!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%'^!#:MD!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$3S1a!sKE!s$~!tQ$bO3S1cO2Q!s0%d!#FN<aO3S1eO2!s0&f!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%pb!#u#D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$aS1gO3S1hO2Q!s0%iQ1MQ!s+&!$OA7ZO3S1jO2!s0&kg00HiS1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2f3Q1UQ1YQ1xg00IES1y!$wI/z!sE'wQ!s2,v!s2-u!s2']Q1tQ!sd,[O!t$+s!sU-r!s2'`Q1q!sU-^!sU&dQ1p!s=-b!s=&fQ1o!s=-a!s=&iQ1n!s=-!vg${!s@'mQ!s2&kQ1l!sL-ZO3g00IgO4!s$=g00JCS1|!${k&S!${t,>Q1XO2S1}!s:'!s/>DQ1[Q!$xT$!sI>^Q!$u-$!s7+bQ!$Uo$!s7+aQ!$UV$!s7+gQ1hO2S1~!s:'~!sC-ZQ!y?%!%,w'!s$<S20O1eQ1|Q!$}a$O1eg00KIS21Q19Q1j!s+$:!s+$NQ15!$~H%5Q1X!s/F\!sA=_!s/'c!s/'e!s/'h!s/+f0!u0=!t^3J!ue$5O1S22O3S2!sK$i261lpB0126Q!uH&J!uH~!uHEQ1j!uIE!um%!u,%g00KgS24!t~,4Q1JO3O2Q23g00LAS25!uw%O2O6!t7'jQ22O3Q!sA&j!sA%:Q19g00L_S26Q20O1Q26Q1VO1S27O3e!v4&26!xz+Q!s>%24Q1;Q1P!sR$O2O9i271JpB2127i282H!%/b$8i292H0!s2$9i2:1L!s1$:i2;2b8!s2$;i2<1S!s1$<!%0$$o").
Qed.

(**                   (round m50: this text ran into the box's 1200 s limit; 650 s in the twin): the state's cells as
    its 168-byte head and its tail (lens, work, codes, sane ..: 7008 bytes of zeros from S + 168). The set-up stores
    touch the head only, and a large cell in a hypothesis the stepper carries costs each store tens of seconds
    (      's note in A_ibiF), so ai2_acc and ai2_sS2 walk with the head, keep the tail aside at the entry memory, and
    glue the two at the end. *)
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

(**                   (the fast edition; measured in build q79): nshz_al with its side conditions as premises, in the
    form the walks hold them (0 < P and P mod 8 = 0 from the geometry; the two conditions on the length by
    computation). `rewrite (nshz_al P len) by (Z.div_mod_to_equations; lia)` cost 27 to 30 s per use over a walk's
    whole context, and ai2_sS2 used it sixteen times. *)
Lemma nshz_al8 : forall P len, 0 < P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len P0 P8 L8 L0. apply nshz_al; [exact P8 | apply Z.lt_le_incl; exact P0 | exact L8 | exact L0].
Qed.
