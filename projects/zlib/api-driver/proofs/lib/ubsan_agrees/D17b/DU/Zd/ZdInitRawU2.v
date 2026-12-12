(*              (          , C' gate:              /                 ): ZdInitRawU's layer A walks, part 3 of 5 (cut at a
   segment boundary for the 240 s cap); ZdInitRawU.v re-exports every name. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdInitCellU.   (* sl, sl_len *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRawU2 () := KReplay.lz_vm "#$MHI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!uj:5!uZ$7Prelude5bvmap!tAG1!tA<4list00I!uq=Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib3Mem7mem_invC:!sjU4D17b2DU5DUImg5psegs!tZ[5Frame3stkC56Stdlib6ZArith6BinInt1Z3addC!y=@;bv_unsigned!yD>Z03!t3<2le!s`@2!uW[4Step8rw_cellsC;!w5]2Zd;ZdInitRawU08di_frame!uJ>t!uJ@1!w9=pow!zZ25Logic2eq00!s]<6modulo!s`9or00!uum15zs_st!swodi_s1!u283and!u3o2!t:$2!|Ba5munchK!#3H@2!#3h<prod!#6[-!sF81!t-B1!u:bwmono!|i\Exec3evt!sg[6MState2MS!#4mamkR!#4P@7Z_to_bv!|I=shiftlK!#9zB!yK\8PropExec7seg_romC!{P75proj1!sA83notC!#>3X5wview!#:M^2wa!#4>9x!#;N`3mrd!w;D!{Lb:!}`$_refl!sob!|=$!so%!#4;l8r30_cut3I!tk[Cells4cell00K!skf1!skg2!skg5!y2<3nat!#E/-!sE71!wliCellU2sl!#=E<div!}j23Nat;of_num_uint!tw26!#>L$4uint!#8337Decimal!sD%7!sD@:!sD@!t$A;!sD@8!sD@2!sD@6!sD@4K!#3Q8q!#AH=6of_na!#9`[!yj%:cells_siz!#C;<>pow_pos_nonneg!#5L74True!#Bf=:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!tT;7div_mod!zu=mu!{:==mod!u~$bound!sMAneg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w@=!#8^[9LiaTuning9zify_doneI!w75:ZM!s1';!uf%!t2$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#EN<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#GY>!uq$1!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!#I]>!sF$1!t@A=!t@0C!y}<4find!#Dk78eq_ind_r!#F=[StepFast;sf_evt_stepK!#\'C1!#He@D!#He%_obligation_1K!#[+?5Instr5instr06!sRHmsize04K!#\+G4tree02!sSO1!#HeY:fetch_wo!#G%=!y6%2!t0Z8is_ecallI!vrM!#_LBDecodeC:d!s-$_any!yjd?sf_install_loa!#\\A6bv_add!#aCH4sext!svA:bv_extrac!#ZM>N!xUM6BvBase@le_bytes_to!xS&!x3X>!#f1&result01!x;A3Sem4core00K!sOJ1!vjI9bvmap_set!x`hload8_direct!#4c+5Lists7ListDef6firstn!sE<repea!t]e=sf_addr_ztobv!#6@;trans!#UWc9b_add!zV$!sqZ4StepD!#eH&_!#6C&add!v$d6!v$$2!snd7sf!#Sw_!vL+6!uN$i!}yA9bv_!v'%!#6#Y=ov_read!}g%!#Ww^4sx32!#Km`6c!tTd3le4!sf_@sext!#5l&_!ss^!zi$@!#kE&!w&%!#O,b7cell_at!#BS;3nat!#],\!t3%5csize!{nd<!#5?%_goal!#@<M3!#A<M7!{[Z<write_to_mem!z+b8!vHd@!#>C,store!#<]Q=Z_to_!#<b&!t]h!tU$!#:A'!{h_>!{h+!#S-$!#8G_!#y1%!tm%_!#33`!sx$A!tl+!sy%ok!ucj!yw$!}>a8!~K$up!vR\3TacA!uN%lb_of!wH&!#3B:6length!t<fu!t<-!st^5dfa!z<]3Tac?!y?&tx_introK!sr^4ibn!#tE4!#wM,!#n{87f_equal!sC86eq_sym!#\R;9add_assoc!vf`ib!{?^3Tac9!vf+!sl_!#;S+frame_h!#T~5;ZifyClasses7rew_iff!sMB5mkre!v~98if!#Bk%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morp!vCC6eq!vB$!yY24Znat5Nat2Z9i!#fQ&!#_oE6!#\YH3!#;{^:!#3o$_le8!#b5?3!sD@1!uDF!t-7!#ci:2!upD5Psatz!vAF!sO&2!tLN!uDG5!sJF3!x-I5!}~_=!#yL$!#Az$h!#m>75False!#E`]Frame6insid!#np<7add_0!#`i\3Tac6wds_okI!#6^^wdesc!#yw\!sj-1!uA_>!w^/wd!wBa;!#~0$!#@V_3Tac;stk!yA'C!#Z4C2w!yI\!$/y%6w0_lit!t9E5alu64!#K3Galuop!wb]!#U$'8alu_addi!#LQM!#J}d8sf_congT!y#aB!#=T'transport!swa=disjoint_from!#52E1!$,Qm=r30_run!#{Z%!t#m9r30_join3!#H7;3app!t@n:sx32_smal!$0jn:shl1_range".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdInitRawU0 ZdInitRawU1.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app, for the     cut *)

(*     (        ,           ; PROOF-ONLY, no statement changed). The stepper sizes a store's target cell list, and every
   list it transports, by `cbn [cells_size csize Nat.add]` in unary nat. The state's list (di_pieces / di_x) holds two big
   runs (CB 2804, CB 2880: 5684 bytes), so every store into it, and every transport of it, cost ~15 s (Ltac profile:
   86 % of ZdInitRawHzU0 in that one cbn). Around a walk that stores, [r30_cut DS] cuts DS at the runs: the cells before
   them at S, the runs at S + 204 hidden from the stepper as [id], the cells after them at S + 5888, with a write set
   that leaves out the runs only; [r30_join DS] carries the runs over the walk's memory in one transport and joins the
   three parts back into DS, a plain list again. *)
Lemma r30_runs_size : forall x y, Z.of_nat (cells_size [CB 2804 x; CB 2880 y]) = 5684.
Proof. intros x y. reflexivity. Qed.

Lemma r30_cut3 : forall segs m A pre x y post n,
  Z.of_nat (cells_size pre) = n ->
  rw_cells segs m A (pre ++ CB 2804 x :: CB 2880 y :: post) ->
  rw_cells segs m A pre /\ rw_cells segs m (A + n) [CB 2804 x; CB 2880 y] /\ rw_cells segs m (A + n + 5684) post.
Proof.
  intros segs m A pre x y post n E H.
  apply (proj1 (Startup_kit.rw_cells_app segs m A pre _)) in H. destruct H as [H1 H]. rewrite E in H.
  change (CB 2804 x :: CB 2880 y :: post) with ([CB 2804 x; CB 2880 y] ++ post) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n) _ post)) in H. destruct H as [H2 H3].
  rewrite r30_runs_size in H3.
  split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma r30_join3 : forall segs m A pre x y post n,
  rw_cells segs m A pre -> rw_cells segs m (A + n) [CB 2804 x; CB 2880 y] -> rw_cells segs m (A + n + 5684) post ->
  Z.of_nat (cells_size pre) = n ->
  rw_cells segs m A (pre ++ CB 2804 x :: CB 2880 y :: post).
Proof.
  intros segs m A pre x y post n H1 H2 H3 E.
  apply (proj2 (Startup_kit.rw_cells_app segs m A pre _)). split; [exact H1|]. rewrite E.
  change (CB 2804 x :: CB 2880 y :: post) with ([CB 2804 x; CB 2880 y] ++ post).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n) _ post)). split; [exact H2|].
  rewrite r30_runs_size. exact H3.
Qed.

Local Ltac r30_pre l :=
  lazymatch l with
  | CB 2804 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30_pre t in constr:(c :: p)
  end.
Local Ltac r30_rest l :=
  lazymatch l with
  | CB 2804 ?x :: CB 2880 ?y :: ?t => constr:((x, y, t))
  | _ :: ?t => r30_rest t
  end.
Local Ltac r30_cut H :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?l =>
    let pre := r30_pre l in
    let r := r30_rest l in
    lazymatch r with (?x, ?y, ?post) =>
      let n := eval vm_compute in (Z.of_nat (cells_size pre)) in
      let k := eval vm_compute in (n + 5684) in
      let HL := fresh "R30L" in let HM := fresh "R30M" in let HH := fresh "R30H" in
      let MU := fresh "R30MU" in let WM := fresh "R30WM" in
      change l with (pre ++ CB 2804 x :: CB 2880 y :: post) in H;
      destruct (r30_cut3 sg mm A pre x y post n ltac:(vm_compute; reflexivity) H) as (HL & HM & HH);
      clear H;
      replace (A + n + 5684) with (A + k) in HH by lia;
      change (rw_cells sg mm (A + n) [CB 2804 x; CB 2880 y]) with (id (rw_cells sg mm (A + n) [CB 2804 x; CB 2880 y])) in HM;
      pose proof (munch_refl [(0, A + n); (A + k, 2^64)] mm) as MU;
      pose proof (wmono_refl sg mm) as WM
    end
  end.
(* the parts are found by their types: the hidden runs (the only [id (rw_cells ..)]), the write set that leaves out the
   runs, a wmono from the cut's memory, the cells before (at A) and after (at A + k) at the walk's memory *)
Local Ltac r30_join H :=
  lazymatch goal with HM : id (rw_cells ?sg ?m0 (?A + ?n) [CB 2804 ?x; CB 2880 ?y]) |- _ =>
    let k := eval vm_compute in (n + 5684) in
    lazymatch goal with MU : munch [(0, A + n); (A + k, 2^64)] m0 ?mN |- _ =>
    lazymatch goal with WM : wmono sg m0 mN |- _ =>
    lazymatch goal with HL : rw_cells sg mN A _ |- _ =>
    lazymatch goal with HH : rw_cells sg mN (A + k) _ |- _ =>
      unfold id in HM;
      let M1 := fresh "R30M1" in
      pose proof (rw_cells_transport sg _ m0 mN (A + n) _ HM MU WM
                    ltac:(rewrite r30_runs_size; cbn [disjoint_from]; lia)) as M1;
      replace (A + k) with (A + n + 5684) in HH by lia;
      pose proof (r30_join3 sg mN A _ _ _ _ n HL M1 HH ltac:(vm_compute; reflexivity)) as H;
      cbn [app] in H;
      clear HL HM HH M1 MU
    end end end end
  end.

(* ===================================================================== *)
(** ** Segments 2 - 4: the window / prev / head zallocs returned (W, P, H: NULL or the grant + 32); each stores its
    pointer and calls the next zalloc; segment 4 also stores lit_bufsize = 1 << (memLevel + 6) and high_water = 0 *)

Definition di_s2 (b : list byte) (pv wr wb9 ml W : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (CB 8 (sl b 112 8))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).
Definition di_s3 (b : list byte) (pv wr wb9 ml W P : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).
Definition di_s4 (b : list byte) (pv wr wb9 ml W P H : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P))
    (C8 (Z_to_bv 64 H)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6))))
    (CB 4 (sl b 5904 4)) (C8 (Z_to_bv 64 0)).

Lemma sllw_64 : forall ml, 1 <= ml <= 9 -> bv_swrap 32 (64 ≪ (ml mod 32)) = Z.shiftl 1 (ml + 6).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

(** Common/Stdio_pure.sx32_small (that file's imports change this file's tactics, so not Required here) *)
Lemma sx32_small : forall e, -2^31 <= e < 2^31 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (Z.div 4294967296 2) with 2147483648. Z.div_mod_to_equations. nia.
Qed.

Lemma shl1_range : forall w, 0 <= w <= 30 -> -2^31 <= Z.shiftl 1 w < 2^31.
Proof.
  intros w H. rewrite Z.shiftl_1_l. split; [pose proof (Z.pow_nonneg 2 w ltac:(lia)); lia|].
  apply Z.pow_lt_mono_r; lia.
Qed.

Lemma init2_seg2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo pv S lv wr ml wb9 st0 W : Z) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s1 body pv wr wb9 ml) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_s2 body pv wr wb9 ml W) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) a5 a6 a7
                (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x224))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 W)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x20c))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRawU2 ()) [] "#/$yp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g003BS1;Q11Q12Q16O1S1<O1S1=O1S1>!tE%S1?g003dQ!t@$4PS1@!t7$!t/&AO1S1BQ1:O2!sn'!t6$CO1S1DQ1:!s%}g0055S1EQ!t~%Fg005US1GQ!s%<Fg0063S1Hg0077S1If\O2g008?S1JQ1If]f:g009AS1Kg009^S1LQ19fY!sL$:HS1M!w41!ut$NO1!v&%OO1S1PO2O4g00:fS1QQ1Kf;g00;BS1RQ!sG%SO2Q!s}%ZO2!t#$;`S1TQ1If_Q1K!sB&[O2Q1P!sE$<fS1Uf=fFfEfDfCfBfAf@f?f>O:!t8$>:S1Vg00>VS1Wf<O2Q!tG%=g00?4S1XQ1R!wy/Y!s6$!x\$ZO2S1!t9$XQ!s>&!y7$\O2S1]!tL$?QS1^Q1Gg00?kS1_f>Q1ZO2Q1WO3Q1VQ1Wf>!tA+?!so-!y=%@!tE+`O1S1aO1S1bO2S1cO2Q1]O2Q!t+$Q1_f@!t#,g00@KS1d!s}&B!u8'!s%+@!t$/eO1S1fO1S1g!wQ'hO2fA!te+A!sf7!s+/@!x9&i!sd%j!sm%!s$,S1kO2fBO2O2Q!td+CQ!t5$D!t5&!w}$cO2fC!sM4kO2fE!sM/d!sM,!xg$ifEg00@eS1lfDO1O4!s>&j!s>$B6f>fFfCfAfBO5!xb$CGS1m!sv$R!u}$fC!t,$fC!wA'5!u,%n!t3%!sQ%n!sL4!vX$oO1S1p!sO%?Q1HQ1If0O2Q!{y%1fL!zT,kO!zT%S1q!tr+2!sE,l!sE&Q1UfNfWfVfUfTfSfRfQfPfOO:!s[+3fMQ1lfL!ub-4fMg00CbfFfNfKfIfJfGO6!ud$E3S1rg00F7S1sg00FWS1t!~3%O2S1ug00G7S1v!s9%fNQ1KfN!w=$!se$GWS1wQ1uO1S1xO3fsf5!yy$H7S1yQ1Iftf6!s7$I;S1zQ1Ifvg00J<S1{g00K>S1|frg00L@S1}Q19!ug,q!ug&O2fpfofnfmflQ!sJ$fQO2S1~!s3&PO2S20!s3%Q1WO2S21!s4%g00LfS22!x7+L!wO%!sP%YO2S23Q!sS'!{,-@!s%7!{9/a!zx&24!{33!s$&2S25fgfffe!t''KfP!|74!s%+!{z526!ty,fKO2S27!s3&OO2S28!s3&NO2S29!s3&MO2S2:!s3&LO2S2;fdfcfbfaf`f_f^f]OOft!ue4!uP+!~`2!s/%!~U'2<!tm/=O!uc0>fsg00MFS2?Q1:O1S2@f7g00MhS2AQ1IO1O7O3!#;;$!s+Gi202m1pB1120g00O1!|r$W!v$%B!}&'!y@'j!|%+]O2!zf$mQ1QfL!|x%Vf0Q1q!}b&g00OLS2CQ1^Q1>g00OeQ1Ifpg00PbS2Df1O1O3Q2?Q1=O1O3O1g00QaQ1=!s%$!s[&R;Q1IfqQ2Df2O1!{E$S;S2EQ1=f0O2O3i211bpB0121O2O2!uK'21a!uJ$2O2f@O3Q2Bg00S]S2FQ1sQ1uQ!|u+JQ1KfJ!|u&Q1xO3S2GfoO2Q1rQ2Gfofo!tE$TfS2H!u8$O2Q!}#%pfp!sA$Uo!ts$fLQ!~6$WCS2Ig00XHS2JQ2:O1Q1sQ!s9$YMS2K!y,1@Q!#<i&O2O1S2L!sS+ZRS2Mg00[WS2NQ!s%'g00\6S2O!y4%P!s,%Qg00\US2RfEQ!sR-!s%1Q!yi'SO1S2T!yy,UQ2QO3O2!tH%Q2MQ2TQ!sr5U!sX,VQ2T!sXF!s%/V!{--!sl&W!sl5V!slBW!sl5XQ2V!sl/!v~&fJO2S2Y!wC'!t+$Q!t+B!s%GX!tP3!tX,Z!s1,[!s1,\!v|I\!sX,]!v|U]!t\5^!sl5NQ2OO1!sqB^!sq5_!sa'!sv2S!sq,_O1S2`Q2S!wQ6Q!#8g,HO2S2aO2!w^,!wv'!s@$b!s>4Q1KQ2aQ1M!#A_$2!sa/!xAg`!uc3c!uv3!sA,d!x9Id!sX,e!x9Ue!tF5f!slUf!sl5g!slUg!sl5h!sl5!wJCh!sl5i!vh2!y@5Q1KfI!s3$eO1S2jO2S2kO2S2l!yS6Q2k!s<71KQ2l!yQ9!sI&g00]cS2m!t<&nO2!#E'&!#Hd$2n!z04[!#3Kei!v03!s$;S2oQ2[!w6R!s%~!s%@o!uFE!s$aS2p!}85!v+7p!sX,q!sX+wQ2IO1O3!s$YS2r!t76q!t7,s!v7=!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%gsO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$iS2tO3S2u!$gO~!$gO]!s%~!s%~!s%~!s%~!s%~!s%0t!zTE!s$~!s$>S2v!sKE!s$~!s$~!s$KS2wQ2vO3S2x!$xK3g00^@S2yg00^_S2zg00_<S2{g00_ZS2|Q!s%$g00`8S2}!s|1~!$xZ<yQ2zQ2{!sa&VS30g00a4S31Q!sl232!$r2<!sl'!sd%RS33Q33!sg44!sgGQ33g00b0!sd45!sd5Z!sd7!v#$!sb26Q2Z!$|A9!sb-!vk$bN!sd47!$}#<!tH/1!uj78!sb+!$u,6S3!%;l43Q1`O1S3:!sm/;g00blS3<Q1GQ3;O2S3!%6;$Gg00cFS3>g00cfS3?Q2rO1O1Q3;O3df6O:Q1m!%@B%qfLQ2rO4!s8-Q1KfL!sw&@!uV-tQ2u!ug0vQ2x!u<24!sk-Q3@!u?1!uE/!s%%!$|:7S3AO2Q39O4!%D%'!sz$rfM!tK'JQ29!$}o+L!yS3FQ!%5-;FQ!%4o;FQ!%4D;FQ!%3q527O1S3B!tK6\!tK=]!tK=!%1k?FQ!%1@@FQ!%18FIO2S3C!%186!s@$D!%&e73C!%18@FQ!%0';FQ!%/l;FQ!%/A;FQ!%-n;FQ!%-C;FQ!%,pIJQ2jO2S3EO2S3F!%,R63E!%,h93F!%,h?Q!%,c$J!%,c$!%,V:FQ!%+G;FQ!%%\;FQ!%%Ek!~L/rQ1KfM!~L&G!tC-t!tC&sQ2t!t^2v!sA&!#:7$O!~`9r!vN$GQ!~'$!x45!#9u:FQ!#9J;FQ!#8|;FQ!#8Y;FQ!#88;FQ!#7m;FQ!#7LAO4O2Q!%N%$tQ1{Q1|fp!y>,!%GX$oO!%Mr'nfmflfkfjQ28Q29Q2bfifh!%L'$fdfc!sa+fNQ!%K\%3DQ2:Q2;Q27Q2Y!%J~-f\f[OOfr!s['!%VX7!#6h&!%Jp/3HO1S3I!s8+2S3JfqQ2@fsQ!%Ja,f0!x3&tfO!v8'JQ20!#6q=H!#6q<H!#6q<H!#6q<H!#6q7:!#4,4H!#6n<H!#6n<H!#6nAH!#6nAH!#6nGKO2S3K!~c-!#8}+!#3\-K!#6_@H!#6_<H!#6_<H!#6_<H!#6_<H!#6_<H!#6_JL!#6_%LO2S3M!#6_7L!#6_:M!#6_FL!#6_@H!#6_<H!#6_<H!#6_xu!%W<$!#6_$N!tC-tQ2RfI!#6_<I!#6_Au!vN$N!#6_7I!#6_<I!#6_<I!#6_<I!#6_<I!#6_<I!#6_<I!#6_H!vd'vQ1KfQ!vd&O!vd3J!vd=J!vdBv!vd$O!vd8J!vd=J!vd=J!vd=J!vd=J!vd=J!vd=J!vdE!#:C%x!#:C%t!#:C2sO!#:C'rfq!%a;$!#DB%SO2S3P!s3&RO2Q2;!#:e&!#:\$!#:T+R!#:T&2:Q1~Q20!#;-$!#:}&!#:\&OOfvQ3JfuQ2@fw!#9i7xQ1KfS!xX$!xU3L!xU=L!xUBy!ug$KfT!t#%!x\7M!x\=M!x\=M!x\=M!x\=M!x\=M!x\=M!x\Eg00doS3QQ1YQ1bO2S3R!%oI$!%e`$3S!%`q$!sB$!s?'c!%^y&!%v,%3T!sK'!sY$Ug00eWS3Vg00f3S3W!t&%f1O3pB0000i232HapB0123S3XQ3UQ3V!si'!t'/!sF$Yg00fWS3ZfW!%p<%QQ1WfW!s0'!s;$S3[!s4'_fY!s9$!ts1Q!uY&!sR$\Q3SQ3[!uF'[!uF3]!ta&!u1&Z!u1,!u''^!u'1[!u'3_g00gHS3`Q1KfWQ1nO2S3aQ2n!u++3a!s1+2!sD$b!s4'mQ1KfY!#:P+S3c!uB9\O2S3dQ!wj,\!wj,]!uJ3e!uJ1\!uJ5f!uJ1]!uJ3gQ3Zf^!wJ/^O2Q!w?/`!w?6g00h9S3hQ1Kf[!uK,Q!%fk%GQ2nQ1WO3S3iO1S3j!%us&Kf\!vU&kQ1Kg00hZS3lQ2nQ2mQ3k!#=b%Q1_!s3,!%iA&g00i7S3!sM+!v2&!vj%n!%hu&WQ1_Q1Kf]!t5&o!sG&p!sW%3p!s|&!sz,^S3qQ!sN&Q1V!u0&2S3r!sz$!s7%!sz$^!sz&s!sz&t!vQ%3t!sW$!sz-jES3uQ!sN&Q3i!v2'!xr$_!sl&v!t@&W!uW-jkS3wQ!sA'!s_+!tM%`!s_&x!sD&x!s_-kQS3yg00kmS3zQ!sI&S3{eQ3{Q3hfe!xO%!we+1Z!we&|O1S3}!s<%ffQ1KQ3lQ1ZQ2mff!xf&Q1_!s2+!tA'Q3!sF'!zY'!}9$~!wM/fg!s<%4!%m0$Q40!y_0Q3q!sH&!si$!t_$2S41!w<&1ZQ1_fh!si&!tU$QQ42!w10Q3u!sH&Q3|!w'+fi!s|&!vx+Q3w!s;'!sN+1_fj!t'&3fj!sP,yQ3z!s@+4eQ44Q3h!s7&Q!vH+k!vH0k!vH-!s2%S45!vK1!s=%Q!v@2l!sS&6O2S47!vC$6!vC4!sK%Q!v82m!sa&8!v8&8!v84m!v85n!v87n!v85o!s9$fo!v52!s=%S49eQ49!sQ$wg00m9S4:O1Q1EQ4:O1g00meS4;Q1Gf1O2S4<g00nCS4=Q1G!sE$naS4>g00oES4?!s;&100S4@g010OS4AQ4Ag010oS4Bg011OS4CQ1Gg012:S4D!s1&]S4E!tS$4O2S4Fg013@S4G!ua$6O2O3S4Hg013cS4IQ!s\$!s+'FQ!sM%3;!sM%J!s6'A!s6%KO4g014JS4LO7g014jQ!tw&Q4BO2S4Mg015Lf0f2Q3<g016>S4Ng016^S4OO2S4PQ1^Q!s9$7>f0f2O2Q4OO3dg017j!u'$Wf1O3O4S4Qi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!sr$!#6Z&0!uo$S4R!#@u%0!#GP$4S!uP$S4T!x>$127f0fqO1i287__arith!t%$8!sp,p!sp&U!sp&p!#Ag+S4VO3ei293H16!s^$9i2:3H15!s3$:i2;3H14!s3$;i2<3H13!s3$<i2=3H12!s3$=i2>3H11!s3$>i2?3H10!s3$?i2@2H9!s2$@i2A2H8!s2$Ai2B2H7!s2$Bi2C2H!tL%Ci2D2H!tK%Di2E2H!tJ%Ei2F2H!tI%Fi2G2H!tH%Gi2H2H!tG%Hi2I2H!tF%Ii2J1H!s1$Ji2K7__sat!t|&Ki2L!s7&!sw%Li2M!s7&!t<%Mi2N!s7&!tY%Ni2O!s7&!tv%Oi2P!s7&!u;%Pi2Q!s7&!uX%Qi2R!s7&!uu%Ri2S!s7%2!tr%S!wh,U!wh$!we&U!we,O3g018IS4W!sO%Q1KfV!#Fm-G!#G2%|f0!#E02P!#Fz<P!#Fz<P!#Fz<P!#Fz<P!#Fz<P!#Fz<P!#FzDi2T1z!|'$Tf1!ut%!{2%Xf0O6!us&{Q4X!t&3O!ut=O!ut=O!ut=O!ut=O!ut=O!ut=O!#ONE!&$m3Q1W!#F,$3;!&$n$!sD2KfW!ya&]!&%4%O3S4Yf|O2Q1rQ4Yf|f|O3Q!&%1$}O!&%1&}f}!z&%gS4ZQ1Ip+01@Q1|f{!#Pj2zO!#Pj&S4[fyfxfwfvfu!#P`%ZO2S4\!s3&YO2S4]Q3Pftfs!#Q@2Q1KfY!#Pp%S4^!sY&TO2S4_!s3&XO2S4`!s3&WO2S4a!s3&VO2S4b!s3&UO2S4c!#Q|0ffOOf}Q3Jf|Q2@f~!#QM&g01:4S4dQ1!&8|'!&181!#eF13!sJ7!s5%8O1S4!%x+'S4!%wI44!%vn44hg01:WS4iQ1CQ4h!#:B$jg01;JS4kg01<6S4lQ4OQ4dQ1!&>b$fO1Q4i!s4&!s{$!s\$m!sI'Z!sD-f!sD%!sA$2Q3:O1S4nQ1\Q4iQ!s/$!sb%oO5S4p!t+$5O1S4qQ1{g01<bS4rQ1:Q!s+@g01=O!&3u$4sQ2EQ1:ffO2Q4sO4!s5&pO2S4t!s8/uO2S4u!sm'!s]&Q4cO2S4v!sO$S4w!sT+yO2S4x!tI1!sZ+_O2S4y!t'/tO2S4z!sO2fj!tb&S4{O4O4S4|!s?&{O2S4}!uU7!sa'n!sa+~!tD']O2S50!sO3l!sO'51O4S52!s=&wO2S53!u6:a!sZ+!u6'rO2S55!t&3h!sN+6O4S57O4O4Q2@!wc=!s_'o!s_+8!tB'\O2S59!sO3m!sO+:O4S5;!s=&xO2S5<!u4:`!sZ+=!sU&sO2!t#3i!sK+>!wA$5?!se'[!sS,!t,8^!y_0Q3P!t'5k!t'+@!xp+vO2S5A!sz:b!sW+B!s9&25O2S5C!t$3g!sO+DO4!u/%EO4S5Ff}!#4e&!$%4,!#q+/5G!#3r1O7S5HQ3<Q1;Q1DO1S5I!t4$DQ4jO2S5JO2Q1^Q5Ig01><S5KQ1IQ3JO2Q5JO3dQ3<!#EK$?>S5LO2S5M!#E^'?^S5NQ4jO1Q5L!sR&1;Q1tg01@^S5O!&Dr$5PO1S5QQ2EQ5PQ1vQ!s?$Q4pQ4qO4O2S5R!tR&Qg01AJS5S!s{&R!#F]$B;S5TQ1I!uI'f~g01CLS5UQ19Q4\g01D1S5VQ4n!s7$oO3O3S5WQ2TQ1Fg01D\S5XQ19g01EES5Y!s1&cS5Zf0O1O4i2U2bspB012US5[Q25!#3f$FcS5\!uG%GkS5]Q1?O2S5^!u<$]Q1?g01HTS5_g01I=S5`Q1B!x8$mf0!|-=!s+$5D!x[&qO2S5a!z'%5AQ5BO4S5b!sC&zO2S5c!s_'wQ4uQ5@!y$%d!sI&|O2S5eQ5?O4S5f!}OB!#5c/!#:X%[O2S5!z1$~O4S5hQ!#5H450!zN&iQ4zQ!#4v%5j!sm/!#=2+{!#=2'O2S5k!tW9!s`1fZ!#<r%!}+'4yQ!#4x$lQ53Q!#3z$O4O5f~Q!xd%3J!sc&4!v^$mO3f}Q2@O5p+01@O4O2i2V1x!xA$VQ5\Q10Q5HO2S5ng01ImS5oQ1If~fZ!#AH,[g01K>Q1=!s1&]S5pQ1=!t8$<!#VK$5qQ2^O3O3O2S5r!sb'JQ21O1S5s!s7,4]!#sE+JQ25O1S5t!s7,!}}5!#|L1!s;%!&K$<!t++!tC,MQ2WQ!u$%5qQ2W!#C[6S5u!s/'vQ2^Q25Q5WfD!}q&2IO1Q2E!s}$tO2O2g01L<S5wQ5W!wm%1\O2S5x!s3%3>!&=/$2g01MKS5y!{?$W!y#2!#8D%z!#>4$!&N>&5x!s]%iS5{Q4\Q4n!}o$g0!xe$|!t9&O6g01PFS5}!s7$Q2^!tx$G!sC%4O5O:g01QNS5~Q5nO1O;Q!#Dh,5Ff}Q!#5h3Q!#BWA!#BN1!#BW:O!#B+'60O1S6!wj4S62!s953Q!#BR$63O2O3S64Q4kQ!#BH/b!#A}+!sg$!sM$5!#BC5!t@$!#BC%4nQ1S!#B;&S!sZ%6O5S67Q4qQ1{!}51|Q!#?]'52Q!#>_'!#>F&Q21O2S68Q56!}-%Q2@Q5EO4!#9u5!#9x$HO1S69!u^+2S6:!#9}46;Q3<Q!#9u'64O2S6<!#9u&Q!#9p$5GO2Q6<O3dQ!#9`&Q5NQ64!#9[-!#9C4!u^$O!sx$=!#9C&Q5S!s^%6=!su$!#990!#3N%4\Q!#9/'66O3S6>O3S6?Q2TQ5[Q21!v7$\Q!#8B,Q5_Q!#88'65!#88'!#6{-5jQ!#5P'!#4r$!w%+5C!vv+S6@!#5'/5GQ!#4x6!#4s/6;O2S6AQ!#4n+5vQ2cQ21Q6?!~#8s!}+$5wQ6?!}z&SO2S6B!}z,cO1S6CO2Q!}x%6?!}x,5z!yf%!}m'6BO2Q!}h+66O3Q!}c%SO2O6Q!}^%SQ2c!}^'S!}^'Q5~Q6A!}Y%W!#<M$RWS6DQ4]g01S_S6E!sy&2S6FO2S6GQ1:Q1^Q1;!#I\$6H!s1$FQ6Hg01TGS6I!~I'f0Q2Q!#:v'5V!~?$9Q5X!s+$YQ1CQ!#>&&O3S6JO2S6KQ2@n10112V00021112U00!si%g01ULS6L!ul&!$0G,VO2S6MO2S6NO1S6OO2S6PO3!&UC$S6Q!uS%!#:x+YQ6F!v^$!sA&;Q1FO1S6R!t7$Fg01VMS6S!$1[7UO2S6TO2S6UO1S6VO1O2Q6RQ1^Q!v&-f0Q!uB;6PO3i2W1o!tm$W!tj&6LQ!sw%!tx%!ss$!#?2$0O2S6XQ!uG,Q3<!sD+Q6WO2S6YO2!w#;g01WR!t&$!w/%g01X!s6&6Q!ws$f~!v8/!yp%S6Z!x'$g01Y_!{;%Y!#<6,\!$8&=R!$8&<R!$8&<R!$8&<R!$8&64aO1S6[!tK6\!tK=]!tK=!$8,?R!$8,AR!$8,36V!ty-c!$4k76T!$7n@R!$7n<R!$7n<R!$7n<R!$7n<R!$7n<R!$7nJV!$7n$6\O2S6]!$7566\!$7n96]!$7nFV!$7n@R!$7n<R!$7n<R!$7nlS6^Q2cQ6VQ2QQ6Zf9!#8F46VO2S6_O!&rd$!sA%g01ZmS6`Q!se$O2Q6_O3e!#n/$\3S6aQ2Q!sW%!s1$g01\RS6bQ6VO1!sO%Q1:Q2D!#5/%CO2O1S6c!t2&:Q6ZQ6cO3eO<O6!#D43]O2!#5b%S6dQ5|!#5q&6!#4~1!#30'6!zR$4!#54<YO3e!sc<G!scG!#>C%]Q!#>5$eQ5{Q4]!#:y&!ti'g01]V!s}&eQ2Q!t9$J!#P=%6fO5S6g!t\0!s5$Q6HeO3!#Ef+!#Um05dQ5e!s2';Q!#X6'5=Q68Q!#WV%6h!#B[$6@O4f~Q6:f}Q2@!#F[$!#FLL@!#F4,!#F^,!#F5$!$X73S6!&nM46k!#F5&k!#E2$lQ4kg01^d!#aY0i!#aY-!sn$!sT$!#aY'n!sD-i!#F<%!#E~$n!#E~6!v/%bQ!#R`-6P!#R`%Q5eQ!v>/S6o!#9T+!#Mn,!#En0p!v`5O7S6q!#Eq0lO2S6rO!#Eq06:O2Q6r!#Eq3l!#EqAn!#Eq'sO!#Eq-lO1Q6s!#Eq3!tj%6?!~8$fQ6OQ!#EXA!#VjE6Q55!#V`%3Q5!yp$t!#Iz,BQ5AQ51!#Ia$EQ1:f}O2S6!#dU&!#Ui-5iQ68!#UX&6v!#a@C!#X$&!#Vo-\O2S6wO2Q58O4!xK-!sZ+9!#U[%!#X;&Q!#Vf7|O!#Vf+!tK9!#Vc1[!#Vc2vQ5:O4!}205C!}2&O4S6xO4!#HU%!#3/%6:!#Ho$~!#Ho'A!#Ho4qO2S6yf0Q5~Q6y!#QJ0AQ!zd$!zE7!~#=!#m2=!~65!s/+aO1S6z!}u%{!~&/|!~=3!s$3S6}!~M'}!}w%~g01_PQ4l!~#7|!#lZ,!~e%NO1S70!sI-{!#Q`0!#PL,!$g_+S71!#Qw%7!#3=$72O4S73!~w&!~<8!s%$2=O1S7!#Xw+2S75!v}$g01`<S76!w,&D!#L_+eO1S77O2S78O1g01a@S79Q4_O1O3S7:!~x-7!#Qk1~O2S7!#Qk26pO2Q7!#Qk4~!~xA!uR$!~x$7!#Qk0~O1Q7=!#d'$b@!~z4!#Qp472O3O3S7>Q2Tg01cRQ2T!#<e&_!{W$7:Q1?!#3M5!|F5!~x2!#Iq%!#Lx5WO2S7?O2S7@O1O2!#3G&6uQ!~v'6xO4!|M0p!|M/f0!|J47;O2S7Ag01dO!#OA'!#`0'JQ5gO1S7!$WP'!#J-3S!#J-<S!#J-<S!#J-<S!#J-7`O1S7C!tK6\!tK=]!tK=!#J-?S!#J-AS!$[566N!#FW-4!&tn86M!#J3@S!#J3<S!#J3+S7D!sD6f!ud=g!sA=!#J6:S!#J6JW!#J6$7EO2S7!$j_77!$j_:7!$j_D!$G~%!#J/6S!#J/<S!#J/<S!#J/m7GQ2eQ7DQ7>Q4_f:!#J/47D!~h$3<Q6aQ2T!#[Z$7>!#5l$71O2S7HQ78!#[K%7>!v:,5z!#7:$!#[K&7H!#[K-72!#[K&!sK$!#[K%71Q2!#JO$G!t'&IO4O5O<Q5~Q7AO1O;g01ea!~E-7Gf:O5!$?t'f!$Iv&!#7\%3?Q7G!#80$Q1]O!#hl$fm!#<H'!#8/$[Q77O2O1S7JQ2JQ4cO1S7KfSQ3yg01h?!sU'f!#T~'JQ6wO1S7!#3T'!#3]3T!#3]<T!#3]<T!#3]<T!#3]7]!}:5T!#3Z<T!#3Z<T!#3ZAT!#3ZAT!#3Z67@!tm+!#XZ+!|O/?!#3U@T!#3U<T!#3U-M!sD6f!u_=g!sA=!#3U:T!#3UJX!#3U%NO2S7O!#3U7N!#3U:O!#VeFX!#Ve@T!#3\<T!#3\<T!#3\nPQ2eQ7MQ6bQ7KO1f;!#3^5MO2S7!#V6%!sA'6`Q!sb$O2Q7Q!#V9%6a!sm$M!v2$:O7!'FN$Q!#C#$AQ7JQ6S!t4$O3!~:$iN!}c&Bf\!u['!#v8%f]O2S7RO1S7S!sA'!}m4U!}m=U!}m=U!}m=U!}m8\!{R5U!}m=U!}m=U!}mBU!}mBU!$rXGXO2S7T!z,-!#@X+!z~/!#ahAU!~+=U!~+/U!sD6f!uv=g!sA=!~+;U!~+KY!~+&VO2S7W!~+8V!~+;W!~+A3c!}u7U!}u=U!}u=U!}uoX!}u$UQ2JQ4bO1S7Yf<!}x6UO2S7ZO!}x4X!}x&Z!}x1UO1O2Q3yO;!$F:$!}y&B!#<q%\!#<q%!~,$YO1O3f\g01jZ!sw%Q7Y!$g7$1kaf]Q3>Q2sO1S7[Q77Q3>g01loS7\Q1=Q6S!u0$!'MF$2O1f2Q4PO6!$WT&Kf]!t9%2g01mOf^Q!sk'Q!sf0`!sf'S7]f3!si,KQ1Kf^!si$Q7]O!'Iw%!#tg%Kf_!s@$S7^!t-$n]!v<$GQ7^!sC&1O2O3O1Q2?!'Qw$7_Q1;!s1$g01o_Q1Kfa!si&`!tb07B!t]'afag020kQ2E!#A_&!s1&!#RC'!#Tr%7!x,$cO2!t=$G!tE&GO1Q7_O5S7df3f2g021nS7e!tx'`!tR&1O2S7fO3Q1m!sA&1KQ7`Q7aO2S7g!sL&c!#S}$hQ1mQ3V!s+&3!|=$iO2S7jO2f1Q7eQ7hQ7jQ5y!so,!$Zb$KQ7!$_h$S7k!sz%1KQ71!$\,%S7lg022I!$I\&!$Uv%1ZO2i2X1tpB012X!te$ff1O6g022fS7m!u@$lQ7kg023B!uE$Q1ZO3O4O6Q7eQ3VQ7iQ3y!s2&3VQ3yQ3yO4S7n!#Zh$g023efa!t%$gQ7dO4eO7g024g!u{%fa!s;$g025mS7o!#9l%HQ1Kfb!x/&p!w~$LO1S7qfbQ7d!sC%26O2S7r!#4]2[!$Nv<[!$Nv<[!$Nv<[!$Nv<[!$Nv<[!$Nv<[!$NvBS7sf0f;Q4W!#JM$Q6a!'^v'Q1Kfc!ur&tQ6C!xj$fc!vI&uO!#I,%Q7uQ3>f0O1O2Q7tO2O2i2Y1n!xW$Yg027:S7v!sR'p!|1,7q!|+%wO2S7x!'TE%!tG'b!|4%7w!}f&S7yg027aS7z!ym'QQ1Gf!$n,$!$m|$GQ1Gg028FQ1Qf1f0O2O1i2Z1y!sJ$Z!sP%S7{Q7x!t4+!si-7!}7$|O2S7}!s>0wO1S7~O2g028dS80!{A-!{J,!t[0!s19K!sS&3<!tw%9J!u&+9mQ1K!u&&4O2i2[1m!s]$[!ve%S81Q7pQ7}Q!tM_81fbfb!tN%fbO2Q77Q7|g02:QS82!xj$!sx'3>Q3>!sp:6a!#6<%!xe'!vx&83Q2eQ71Q7IO<S84OBQ7wQ7~!#P-&~!#9q%G!s=%O3eOBQ1]Q1]!#74&!'h\,]Q1]O3eS85O<f3O4Q7yQ!y]&WQ!z<+W!zQ&1O2S86O2S87Q!y8=7{!sX$W!t='WO2S88Q7u!sl&|O2S89!w%ccf!$/=%fc!w%'Q84OBS8:O<f5O4Q87!uA$!#R`&dO2S8;!#Rc%dQ7[O2S8<!{]%8=O2Q1mQ!sF-!%$%$]O2O2S8>g02;6S8?Q8;Q8=!sN/!tg-3;O1S8@O2S8A!sa$g02;_S8B!s\$;Q3<p-0Q8!t#$^!s1%Q8;O3eO3!vmA8<Q8A!vOcdf!$J3$G!v$%CQ7[Q8@Q!zPN83Q2sQ3;Q3=O<S8D!yn+85O<O6f9O4Q!vI$<ES8E!#>u/!#K/$_O2S8FO1O1S8GO2S8HO!'b+%Q3>Q8HO1S8IO2Q3RQ3TQ3XQ3YQ3Z!$rb&!x5%hO!$z],43!$|S2\Q3]Q3^Q3_Q!$}^$h!$vU$8J!$w6%!s^$8JO2Q!$}S1j!sO&K!$y9/!s~'dQ3eQ3fQ!$|?$o!t`/oO!$|?0q!$rA/!sg'hQ1Kfl!t2&L!$x2%!$|#,m!sA&MQ!$t%$!${z$8M!$x9$8NO2Q1_!s6'O!$t'-!s;'Q!${m4n!s{&O!sl&PO2Q1VQ8P!uZ0Q3qQ!sI&Q!${]4o!sj&Q!sj&R!uo%8R!$t@2Q!sI&!${X2p!sg&S!sg&T!$tO0Q!s?&!${V2q!s]&U!s]&VQ8U!$t_0Q!sB+WeQ8WQ3hfv!$uC%!$wo&wQ!$wo-w!w`&Q1_!s2+!$wl-!s:%!$wl2x!#Be$8X!v[&X!xN0Q3q!sH&!$wi2y!s^&Y!vO&Y!$wi3!sH%!$wi/z!s[&Z!$wl1z!sQ21_f{!sQ&[f{!$wo1!s@'\eQ8\Q3h!s7&!v5,|!v50|!sU&]!v8%!s5'^!v;1|!v;8}!sS&!~9$`!v>$_!v>4}!v>8~!sa&!%/z%8a!v>4~!v>4!#oh$!s^%b!vA1!sA,!vD/!#X]$!sW%c!s3$!vJ1!sF/deQ8d!s]$wQ!${9-Q4<Q!$z}'2<jS8e!$y#+@Q4A!s%$BQ4>!s=9CQ!$z:+H!$z&%1SO2S8fO3g02=NS8g!$z[2!#<[$hO3S8iO4Q4LO7!t/G8i!t/'!uI$jO3S8kQ8gQ4H!sl&O7Q4MQ4QpB212!$u4$!$u%$6pB!$yi'!#Es&4R!tx$Q1Kf0!ta&l!#5O%KQ8!%$I&R!w}&127f0p+01CO!$w#$8!#Fe-!#R5%6O2S8m!s}'!s;%!t$%n!t$,!%$C%8mO2O2e!sr$!$v2$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!$xd$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!v_%R!s+$Si2\4cstr!s4$\i2]3HB!$wz$]i2^4dHa!s4%^i2_4dHl!s4%_!v=,7r!#Ir$7p!u{+!#I<$2TO1S8oO2Q7r!v'$!#IN&9Q6wO1O2g02>5S8p!s5%6!sy0!#lX%!&\+$!t',7x!ss'!#Vt1HQ2DQ7pO1Q7qO3Q7rQ7sO4Q!#O,'IQ7uQ6SQ7SO1S8qfcQ7dfd!#L~%!$Yy'!$Yq-!#>7$cO2O1S8rQ!$X@'8sf1fN!#M$7fe!un$gO1S8t!z:%d!#L}$8!#L}+8!#L}+fe!z=%012YQ!#Lr+u!#Lr+8!#Lr$8vO2S8w!#Lr-86Q8vO!#Lk%8x!#BeAw!sY$9!#AJ/vO1S8yO2!#B}aQ7uQ89Q8:Q8vQ8y!#Gb%!t#$!#4y$!s=$!#IC-85O<f4O4Q8x!#I%+8!#I%/d!|g&zO2S8{!#I%F88Q8u!sa&|O2S8|!#EMf8C!#Ho/}O<f6O4Q8{!#Ho/eO2S8~!xr+7[O2S90!wa%91O!#Ho$!sF,3;O2S9!#Hr'93Q8?Q8~Q91!sL/8@O2S94!xb%8BQ8~Q8~!#HX&!#MA$!s1%Q8~!#HXE90Q94!v1cef!#ws%!ui$95!#HX&!#Gw3:O4Q93Q!#Gr7`O!$]h$2S96!#Gl-96!#b/$!#Gi0!%;:&!w/$i!#F/-45!#GiCi!#Bh$97!#Gi-97O!#Gi3k!sO&8!#GiEp!#:@$99!tc&pO!#Gl0r!#?+/!s+%S9:Q3h!#Fn+!#Ge&8OQ!#G[/!#Fm%9;O2Q8P!#GS1O!#GS4!#FR$VQ8R!#G>4Q!#G>7!#FK&9!+?,%9<!#G44S!#G44!#F/%!#G#2U!#G#7r!vl&=!t9&>Q9=!#G#1!sB+?eQ9?Q3h!#FA'!#Cp&xQ!#Cp-!#F#$O2Q8X!#Cc0!#F@%!#Cc-8YO2S9@!v6$!%Ms0Q3q!#F9&!#CY1!#F<%9!+?9%9A!#CY3!#FF22m!#Es&!#Fn0{!sN28^f|!#Fd1!#E~%9BeQ9BQ3h!#Ex'!ur'}!ur0!#F$%9CO2Q8_!uu1}!uu6a!y&&a!ur4~!ur7!#Ep,9!+@y%9D!uu3!#Ez6!#FS$!#EZ%9E!#FS4A!sW2!t:%B!sW&F!s3$!#FS4!sF'GeQ9!#4Q'!#FV0g02?<S9HQ1GQ!%Bo$2O2f!s=$ZS9IQ1GO1O4!#Fy,@8S9J!#EY7!#G8]!#Fo&1hO2S9KO3S9LQ8gQ!%CD%!+H^%2S9M!#G,M9M!s|'!$M;$9N!sy$F!#G&+2?Q4AO1!u0X!to&!t8'8hO3S9O!tmOOQ8jO3S9P!te2O8!#Hk@i2`4__x!#@|$`!xE'!#Ao&0!+H8$1!#@m&f1!+Gz$0!~R$!sM+1!sM$Q1Kf2!#>_$9Q!sX'Q9Q!yN$f1!#6z/127!s+$`!#IU$Dp+01EfqO!%@|$!#I\+!sC$!t+'p+01C!t/&R!t/,R!t/$!sP$!#IS~!#ISm!s+$\!s+$]!s+$^!s+$!#I4+fdQ8tO2Q!#ku08oO2fd!#I&17RO1O2Q8p!s0%6!sj/!#H|$8!#H|'!st&8w!sl&!#H{1IQ2DQ7uO1Q8qO3fdQ8!#Hz/JQ8u!#>p/^O2S9SO1O1S9Tfd!#q-$!$Ep$p+01FO!+Kz%9!$#N/fgO!#oW'Jfh!#}0+Jfi!s3/j!s3/k!s3/l!s3/m!s3/n!s3/o!s3/pO1!#}G>S9Vf2fY!#p_:!uK,G!uK+W!#pj'e!#Jk$9X!zR,X!#pj+9W!#Jl68!#Jl,9TO2O1S9YO2S9Z!#Jl/zQ9YO!#Jl%9[!#DyAZ!sY$|!s@/9YO1S9\!#Jld8uQ8|Q8}Q9YQ9\!#Jl%!t#$!#9:$!s=$!#Jl35O4Q9[!#Jl+9XO2S9]!s4&!vY%!~,$!ya$_!#JoI9X!sa&|O2S9`!#Gdf95!#Jo-9aO<f7O4Q9_!#Jo/fO2S9!#Ex$Kff!#Jo%c!wd&dO2Q1mQ!sF-!#Jo$e!#Jo'fQ8?Q9bQ9d!sL/!#Jo$g!#Jo'9bQ9b!#Jo%9bO!#Jo&!s=$!#JoFcQ9g!v1cfff!#Jo%!ui$h!#Jo;;O4Q9f!#Jo8a!#Jo$S9iO2S9j!#Jr/j!#Jr6!%^3%!w2%j!#I5$47!#9&'00!#Jj3!#jz%!t#&8KO!#J`0!#j5%!#JV@!#j|$S9k!tG&qO!#JV0s!#C5/!s+%S9lQ3h!#Iq+!#JV'!}l$!#JV+!#Ib$O2Q8R!#JS1Q!#JS4!#Iq$VQ9<!#JS4S!#JS48V!#7t%V!#JH4U!#JH4!#IP'm!#JK1!s?&!#JK2s!#JK%n!sD%9n!#JH2!s?%S9oeQ9oQ3h!#Ii'!#GT&yQ!#GT-!#IV$O2Q8Y!#GQ0y!#GQ49AO2S9p!v'$A!#GT3z!#GT48[!v&&[!#J>3!#In3]!#J71|!sG3_f}!#J71!#I`&qeQ9qQ3h!#IU'!ua'~!ua0~!ua+a!ua1~!ua6D!xc&D!u^3!#IQ,!ua0c!ua&c!#J&6!#IQ2!#J&$!#I1$!#J#4B!sT2!#J#$C!ud&r!s3$!#J#4!sF'seQ9sp-!#3p4sQ4:g02@\g02AHS9t!$%c$B1S9u!tc$SO2Q!s<$Q!s7&PO2!s1'OO2O3O3g02B!t4$v!sv%Q!s/9!#KF$!#=\&!#j~'!#KI$!#KO-4O2f2Q!#KJ'f!sJ+!s8%f3!sN&5O2O4!#Kj+Q!#Ke8g02CFS9w!#KjU!vA%!$@G$O2!#K^,eO2!#I+%g02CjS9x!sm7f7O6!#K3,!#MTm!#L@%!t[%@!#M;'y!#KLHFQ8gQ!#Mh'!tpy!#OF%!tp%5O2S9zQ!#OF${!tL$!tyPz!ty~GQ!t`&!#PpH!w@%!t`N!yxGWO2S9|g02DNS9}!tY-!t&_9|Q9}!tx,!tva!#Qo$yQ8fO3!#Ql/!#SQ_!%q/71P!#Tc$~!t;+!#SdI!#SV$9~!#SV,!s$/!#Sb@!#SZ$i2a4__x!%62$ai2b4__x4!s4$bi2c4__x5!s4$ci2d4__p!%px$d!#6X6!#9+$!$OR%4O2f5O!#T5,2!#TK$3O2!$;P$!$ud$!sE+5!#T{$4!sE%!sb$!sE/6!sE/Q1Kf4!su%!+n'%VQ1W!t=%!s0$8!sM+8Q1S!sM%!$?%/7!#M=$:0!#x>'8!#Ib$:!#VL'Q:!$Dl$Q:0!#B?2!s+D!#V?'!s+$!+jX$b!s+$c!s+$df0Q1Q!#;'%n!#Uu$Bp+01Fp+01Gp+01E!#O<+fO2fmfpfqfrfufxfzO!#U~$8!#Ok8eO!#Ok%:2!#ym-D!uW&3!uW,3!uW&!wQ$!#W@~!#W@~!#W@-Q9U!#RV$!#v908oO2Q9UO!#WB09S!#WB&!s0$6!sl0!#WC$9!+k'$!sv,9Z!sn'!#WD1JQ2DQ8uO1Q9TO3Q9UQ9VO4g02E5Q!%n@49!%n98e!#~m$:4Q!%n<-:5p+0!x2%KQ9XQ8GfeQ7df3f=!#Uh3!$-%'Kff!#UN$:!sx$7!xa'6!#UQ'S:8Q9e!|t+!s`%Kff!%oe$:!|@$QQ:8!#P/%g02F?S:9O!#V,59XQ8IO2S::!#P|$:!$>-%Q9^!s?$!s<&<!#P&@::!sY$`!s@/8IO1S:=!#Uxd9XQ9`Q9aQ8IQ:=!#Ux%:!${B%1G!s=%!#Ux36O4Q:<Q7vQ!v`&!vx'1O2O2S:>!#UjI:6!s^&|!u@dffffQ9h!#Ug,O<f8O4Q:>!#Ud/gO2S:?!xC&g!#Ud$:@!wP&AO2Q1mQ!sF-!$CF-:BQ8?Q:?Q:A!sI/8@O2S:C!#Ua':!sJ$!#Ua$:?O!#Ua&!s=$!#UaE:@Q:C!v'cgfg!#Ua%gO2!#U^;<O4Q:B!#U^8b!#U^%:DO2S:E!#U^-:E!#U^6!&4&%!w+%k!#T=-48!#Tz2!#Uf0!#xw%!sT&98O!#Uf,8N!#U^@r!tD/rO!#U[0t!#N\/!sg'h!#Tv+!#UX'SQ!#UX'8TO2Q9<!#UP1S!#UP4!#Ty$VQ8V!#UP4U!#UP49!,7^%9>!#UP3!#T{32m!#TX':F!#UP2n!#UP7t!#UP$:G!sD%:G!#UP1!s?&S:HeQ:HQ3h!#Tq'!#Rm&zQ!#Rm'8ZO2Q9A!#Rf0z!#Rf4!#Tp$VQ8[!#Rf2!#Tp&!#Rc/^!ux%8^!#UF3!#T}29C!#UF1}!sG28af~!#UF1!$>G%:IeQ:IQ3h!s7+J!uZ+p!#TL$!u]+bO2Q9D!u],S:KQ3!$>\-:L!uf1c!uf&c!uf0S:M!#UQ%!#wf%:N!uo09F!xi&F!uo0S:O!#UW%!#wL%:P!#UZ2!#Td$!v&-S:Q!#U]%!#U#%:R!#U`2!#W:$S:S!s3$!s_,T!#Uc+!sI'UeS:VQ:U!#F4&!$@?;!#K>]!#J?K!#TGV9|Q8gQ!$@iI!$@P%J!#Np+!#T\93O6S:W!#w,D!#Ii0VQ1W!,3f$!#?W01!#E7%!#n#+:!$Ir$!sC%3;O2O2O2f!#4W-!#GO&df0!#?l-p+01F!&79&!s3%!t&%Y!t&,!$''$!#:R%Q:9!#Gl$FfvO!#wM-!tn,p+01E!sm&Z!sm,Z!y9&[!sI+!tw'!t_3E!#AP%!sc&:[!tJ/!#Gf~!#Gf~!#Gf+mQ!#oa%!#CV$oO2S:\Q9!v%2:4!#p5$:!sR$:\!uz2!#H++8F!#H+&!s0$6!t20::!t#1:]Q:;!sl,g02F\Q:5!#E/%3eO:Q1rQ!#G/%!#H@%KQ2DQ9XO1Q8GO3O3Q7e!tr$^Q!&N:%ff!#Vf$:^O3S:_!sC+!sA&kO2S:`Q:`O3S:aQ7iO2S:bO2Q3VQ7eQ:_Q:bQ!$lq$:^ffg02GaffO1O4!sE$aQ7i!#Du&`O2Q!$l_$Q3yO4g02HBff!#IW1ffQ:`!#IL%Q1sg02IES:cg02JI!$q/&W!$q:+k!$p}4O4Q1wQ:cO1O3S:dO3S:eeQ:eg02KM!t<3g!#C;$!,<5-:fp+01M!s'$!#DD%7O2S:gQ9ifgQ7dQ:df5f0fLQ4PO<!w9$!sY%!w9&MQ2DQ:gO1Q9i!#d5%LXS:h!#|q%N!s'$!$w0%h!%4{&:iQ:Df?O6!&;0$!sJ%!sv%NQ!sC$!x+$!sl+O!s'$!sl&i!sl+jQ6SQ8rO1S:kfM!st/O!st&OQ:jQ:k!tg&Mb!sE&PflQ!#R}-LO!#R}&lQ1Kfj!u{&m!#DD/d!#DD&nfjQ7df8faO:!,L%$!t<&P!v&$mO1Q:nO3flQ:lO4!sB&Q!u4&k!$z+,!t%+e!$?p%3Q1?!yW$?!#6K$^!s0$!sh&R!sh&l!sh7f!sh'O3!%j5&Dg02NjS:oQ!%nI$!%Kt%Y!%vV&YO2O3S:pO2S:qO2Q!%n\%:f0Q23O!%lq&:r!sv&!%sB$!sH$Q6Df0Q!s[$!sP,!%m@1Q1W!sH$O2Q:r!uJ$:Q23O2!sG-LQ19!%wC$:s!sR&S:tQ5|!sb+6!t>&:t!t7$e!tM+Q21!tN,eQ:og02OOO6g02PUS:ug02Q=S:vQ:o!%Ju+:p!#SB$wg02QiS:xQ:oQ4n!s>%!t9+wQ23Q1:!%^&/U!%Uj<!%TQ04}!%Uv,p!$,%$S:y!s;2KO2S:z!%U/7fj!vQ$4sO4S:{!s[/OO2S:|!%Uj=fi!v`%!tQ/!%LX7!t1$O1O!&7i2p+01@!tK+~!%WQ+!z~$O2S;!%Z87!sd-D!sd';1!th0n!th$;!t?7B!sY+3!t=/MO2S;4!ud?l!vG,;5Q68!sL,6u!s=&!%z6&;7!&=7Fp+01E!sy+8!t;0oO2S;9O2S;!s\7C!s\+;O4S;<!s@,NO2S;=!u=?mO2S;>!sg+?!sb,IO2S;@!s\2f~!sQ+A!%\:;p+0!,Og$!&3}&;B!un>!sc+fn!#\Z$;C!vy-D!t|0h!s@%!ux4A!sV+E!x4/LO2S;F!uu?kO2S;G!sd+HQ!&>=-5e!s=&IO4S;JO4S;KO4!%T3$SQ75p!#5l$@f2!%\dA!&-p4!s8-4!,CS1S;L!s71O1S;M!%\1%;MO2O3S;Ng02S3S;OQ:v!%[q+3:O!%gX,!sn$!%\9,W!sA'\!s<$:pO4S;P!%gP/!zh5;<Q!yW+!y4'Q23O2S;QQ!xr%S;RQ;BQ!v:%S;S!v=%!xD&!%ga,!%\C/;T!v\5O7Q!%[d-;!z|$UO!%[d075O2Q;U!%[d2;N!%[d@!u_$O4O2S;VO!%[d,!s^$;VO3dg02S_S;!#9<$:!%Y9%!%jb7!v>0I!z,,GO2S;X!#5U$;FQ;H!zJ/PO2S;Y!s\&:{!vh&!#5v6k!#5v';E!#5[0RO2S;Z!w`968!wU&O4S;[!#3wA!#8a%S;\!{t0p!}d%]Q;1O4S;^Q!#8?4;!|9'_Q6XQ!#7L-!~c6Q!~c0`!tZ9!~c2o!~c&a!~c-bQ:}Q;3O4Q!#7:';5Q5CQ;6O4S;c!um%p+01TQ!yo%SQ2@f3!'#_,!#gG$X!#<N$f0O5!#<L-!zr'!zS7!~1F!%g`,7b!}l/d!~#5e!~#'e!~#%fQ!}z/!%fe-!sd$!}u-!&:$'bO!%f{,W!#B,&W!sv%gO4S;h!~3<!}a%!wH/;D!yQ$E!zr&J!vj,SQ2>!}[EfO2S;i!}[2;TO2Q;i!}[4f!}[Bh!}[+j!}[0fO1Q;jO3dQ!}V;!{Y5!z}/;_Q;Q!zl'!zG2;bQ6X!yt+!yc1!uw%!yc=uQ:vQ21!#Cj+;gO3O3S;k!s<$y!t-$k!|$,:s!#\t%!|;-W!s9':xQ21Q4n!sk$!#E]%!sA$6O5g02TiQ1IQ!&a17n!$A0$;l!#qy4;C!#qo/;m!uO$f2Q;lQ!$JB+tQ2Rfg!'0E&S;nO!%;%-v!sD&!'\O%;oO!%;+/S;pfJf8f5Q!&ha$3A!$4,$V:S;q!u#9o!u#&r!u#6a!u#/Q;rf0!#IY%T!#im/99Q9:!$@,3S!#iE-8S!#iE-9m!#iE@!$_^%!#iE$w!#iE$9@!sX1h!#fJ&!%+#/u!#f~$;sQ!$?r-;!&~\$O2Q1_!s3,!#iP-!s;&!%'|5v!sx&t!#g_$;uO2Q1VQ;u!#ie3!sI&!%'|5w!sj&!'#R$S;w!uS%;w!#iz3;v!#iz41Kfx!sg&!'#u%!#j%0!s<'!#j%1y!sZ&y!tC&zQ;y!#j+1!sB+{eQ;{Q:JQ:KQ:LQ:MQ:NQ:OQ:PQ:QQ:RQ:TQ:VQ:UQ3hp!#dh'!#gw/E!#gw+!#f3$E!#gC%!#ef%!s5%S;|!w?0!s@,!%%B1p+01F!sY&}!w9&}!#h=/!#h:%!sK%!$av5!$}L%;~!w3&~Q!$>r5!sK%!#h>2H!z>&!$>r2H!sT2!t7%I!t7%<0!s3$O!$>r3!sF'1eQ<1p-0!#h5E!#g&8!#gX9:W!$2tAJ!#fo3!t-P!t'AKQ!%%F-!#gr:4O6O7g02WF!sE7O5!%&$D!#h4$i2e4__p!#8D$e!vk-mQ1df1Q1QQ4SQ4!&Hg%m!$';%4TQ4R!#h&$Q3V!xs&!#h''!s+$ef0!z:$]!#fM%K!#5m$<2!#46%KQ<!&}%%<3!y_$!sK$!#gs+m!$0<-p+01J!sg&4!s\&5!#`N$1QQ<4Q<4!to1<5!s\+!&'P$!tZ&!sN&!u&%!#gi~!#giiQ;qQ;mQ;lQ3AO3e!$/N%;pO1O1g02WjQ;nQ;oO2O6O:!&xm%2Q;lQ;pO4!#9J0kQ9l!#9J3U!#9J/U!#9J-:F!#9J@x!#9J-x!#9J%p!#9J2!#8V'!#9J&;t!#9@0!#8U%<6O2Q;u!#9;1t!#9;4!#8:$VQ;w!#8~4v!#8~7!#7u%S<7!yE&7!#8t4x!#8t4!#7r&<8!#8m2y!#8m7z!#8m$<9!s]&:Q<9!#8m1!sB+;eQ<;!#8I%@!#8I4A!#8I+9EO2Q8c!#823A!#824!#x]$VQ9F!#7}6B!#7}49r!v/%9r!#7p6C!#7p7!#x1%<<!#7s4D!sW2;|p+01E!#7f4!#:X%<=eQ<=!u|&E!u|5F!#;G2!uN'Q;}!v-4F!v-5!#:G$VQ;~!v-7G!v-5!#9t$!#:2$S<!$&6%<>!v;7H!v;8!#:7&?!v;5I!sW2!t:%J!sW&@!s3$!vH5!sF'AeQ<A!#;&A!#9LB4I!#9L,!%;jD!tt$!#86$3!%;C-L!%;C+!sI$<3!#8/'26O2O3!#6T~!#6Tj!wJ&KQ;r!'2w$;a!#lK%GQ4U!sB$TQ1If5!'3,4j!%`?<j!%`?<j!%`?<j!%`?<j!%`?<j!%`?<j!%`?C<BO!$JR$Tf=Q4V!'2y,4Q4V!sv3i!uh=i!uh=i!uh=i!uh=i!uh=i!uh=i!'UkF2YC!xA%q!se'!#r?&rO2S<C!$r?+!%xm3j!%xm<j!%xm<j!%xm<j!%xm6;!'}e,!tH-\!tH=]!tH=!%xm?j!%xmAj!%xmGmO2S<DO!%u;/;>O!%ul6<D!%xr@j!%xr4JQ;G!sO0!uP'f!uk=g!sA=!%xb:j!%xbJn!%xb$<EO2S<!&8?7<!&8?:<!&8?A9;O!%xb5j!%xb<j!%xb<j!%xbm<G!sx&!#Y1%<H!s6&!#X{%<IQ<BQ3;fDf2f0Q!+0H&!#E{%<GO!+0>'O<!#6O'qg02ZXQ2IQ<!'|Y0<H!uD0vQ<IO2Q<B!t]&4!#{K/!zE-nO2S<JO2S<K!sF$z!#d%%Z!#iWEEQ:z!#iJ%!#i5&4sQ;:!s:$!#hl-T!#qQ'!#gC$;8!sF1VO!&P#9;@!t-%!#hY-!&p5$!sI,X!t='!#iv'!sB+!s]/!#~0$!st$68Q;;O!&v0'!u\<!#sM,J!sb'!sy/tO!#sz8H!sS&!uY/S!uY3!tl'<!#wJ&Q;QQ;1!#jT?UO!&SPQs!&SP168Q;\O4Q!#{v2sQ;]!sH%5CQ;3!v:%!#cq$X!#cq%WQ2@f7!#cq,!$&<%fYf6fFf7f=f>f0f:f9O8Q6LQ<KO1g02[5Q<Jg02\Kfn!$J{2!$I@$!#Lr%tO!$I]0v!#EM/!#Ca&!#N?0!#_Y&!#N1%G!#N?-<6!#N?@{!tK/{!tK%8`!sX1h!#LI+!#N?'y!#N?+<8O2Q;z!#N41y!#N44<:O2Q1VQ<:!#N43!#LC%!#`45{!#M$%!$|#$S<M!t|%<M!#N>3!sI&!#`42|!sg&N!vC&!#NE/!s<'!#NE1}!sZ&!$|<%<O!#NB2!%Ge%<PeQ<P!#KD%C!#KD4D!#KD+<<O2Q:S!#K:3D!#K:5|!vF%;|!#K:6E!#K:4!#_r$QQ;}!#K,6F!#K,7!#L%%!#K&3!#_b2<!{]$H!#Ju4!#LQ&QeQ<Q!uy&H!uy5I!uy-?O2Q<0!uy4I!uy5<@!yA&@!uy7J!uy5!#Ly$K!tb&!%<:%<R!v-7K!v-8L!v-:L!sT2!t7%M!s<$!s0$!v85!sC%S<SeQ<S!#N/A!$KB9!$wo]n!$wj%F!$t&M!sa&p!$x?'!$pX-!$L%[!tQW!$%E$oO1O1S<T!t^-!$KvBQ1!$nL'n!$<K$Qf0Q!-bk&!yn&!%C~%f1Q!t&$!#5p+!#QP'KfvO!']H$8!s\+p!#;@%!$l+$J!sb&!#QY~!#QYiO2O2O6i2f2D!$I~$fi2g4R30!t&%g!t&%i2h5R30M!#TA$hOBOBi2i3sf!tb%ii2j4Heqm!s4$ji2k2m!%er$ki2l2ST!s2$li2m2W!td%mi2n5R30!s5&ni2o2MU!s2$oi2p3dW!uj%pi2q!tH$!sB%qi2r2F!u1%ri2s2Z!u'%s!t{%i2t3dS!vR%ti2u9diet_hull!s9$ui2v3dHd!s3$vi2w3dH!s@%wi2x3dHa!s3$xi2y2C!uv%yi2z2M!w$%zi2{2H!w^%{OBO!s0%i!s0+n!tq%!tY%!s+$!&vO$gi2|4R30M!s4$|!&/`$n211100001012!s/$0!$cI$Ji2}4R30L!s4$}!sT?212!zF%!w>%oi2~3LO!s?%~i301KpB0130i313WBR!s3$1i323ML!s3%!#kT$f!s+$si332SS!s>$3i343PV!s3%4i352P!s2%5i362S8!s2$6i372SH!s2$7i382S!u7$38i393PV!sK%9i3:3PV!sL%:i3;3PV!sM%;!tD$ri3<4LOSP!s:$<!s:$l!s+$zi3=4body!s@$=i3>1W!s1$>i3?3st!sl%?i3@3wb9!s3$@i3A2m!se$3Ai3B2wr!s2$Bi3C2lv!s2$Ci3D1!uC%Di3E2p!s=%Ei3F2lo!s2$Fi3G1j!s1$Gi3H3fs7!s3$Hi3I3fs6!s3$Ii3J3fs5!s3$Ji3K3fs4!s3$Ki3L3fs3!s3$Li3M3fs!w/$3Mi3N3fs1!s3$Ni3O3fs!u=%Oi3P3fra!s3$Pi3Q2t!t5%Qi3R2t!t4%Ri3S2t!t3%Si3T2t!t2%Ti3U3s1!s}%Ui3V3s1!s}%Vi3W2s!v;%Wi3X2s!w\%Xi3Y2a!uL%Yi3Z2a!t<%Zi3[2a!t<%[i3\2a!t<%\i3]2a!t<%]i3^2a!uG%^i3_2a!tG%_i3`2t!s>%`i3a2t!s>%ai3b2!wt&bi3c2tp!s2$ci3d2g!s2%di3e2s!s2%ei3f2!v$&fi3g2fc!s2$gi3h1F!s1$hpB012[i3i1Q!s7$io").
Qed.

Lemma init2_seg3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo pv S lv wr ml wb9 st0 W P : Z) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s2 body pv wr wb9 ml W) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_s3 body pv wr wb9 ml W P) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 (ml + 7))) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) a5 a6 a7
                (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x240))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 P)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x228))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_st in ZS, K. unfold di_s2, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* ld a4 = zalloc ; ld a3 = opaque ; lw a1 = hash_size ; sd a0,112(s1) ; li a2,2 ; mv a0,a3 *)
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sx32_small (Z.shiftl 1 (ml + 7))) by (apply shl1_range; lia).
  apply K; assumption.
Qed.
