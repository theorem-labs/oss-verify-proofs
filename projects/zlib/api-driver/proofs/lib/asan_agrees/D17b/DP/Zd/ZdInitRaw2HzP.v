(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files):        's recipe (                 with               , md5         ) run on the P fa file ZdInitRaw2P, its
   ranges located by content and its names converted by        's zdp_conv substitutions (                ).
          's comment follows as the U text. NEW. *)
(* (U) mmap-port (C2p): part 2 of the P twin of        's                     segments 2, 3, 4, the failure tail and 5 at
   a hook kind, from ZdInitRaw2P's bodies (P splits deflateInit2_'s layer A in two for build time,        's
                       ). The z_stream forms zs_msg0_hz / zs_st_hz / zs_fail_hz are ZdInitRawHzP's, applied to this
   Section's za zf j0 j1. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import ZdInitCellP.   (* sl, sl_len *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require ZdInitRawP.   (* image-free lemmas, imported by name *)
Import ZdInitRawU(swrap_id32, negw_small, di_ok_facts, sllw_1, sllw_128, hshift_val, sllw_64,
  sx32_small, shl1_range, zx32_lbs, pbs_val, lbs_range, symend_val).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRaw2HzP () := KReplay.lz_vm "#$T/I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!uj:5!uZ$7Prelude5bvmap!tAG1I!uQ=Z00!t_<4list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib3Mem7mem_invC:!siT4D17b2DP5DPImg5psegs!tXZ5Frame3stkC56Stdlib6ZArith6BinInt1Z3addC!y:@;bv_unsigned!yA>Z03!t3<2le!s`@2!uVZ4Step8rw_cellsC;!w2\2Zd:ZdInitRawP8di_frame!uG>t!uG@1!w6=pow!z625Logic2eq00!s]<6modulo!s`9or!zj\!v`&o!v`%K!{wA2I!zEZCells4cell00K!sje1!zoA7Z_to_bv!uDB1!yFa<!yF+HzP8zs_st_hz!zBl5di_s5!tqn:zs_fail_hz!#3T_5munch!#69<prod!#9J-!sF81!tQawmono!{X[Exec3evt!sfZ6MState2MS!#7;`mkRK!#;WB!#5nZ8PropExec7seg_romC!#3>65proj1!#3Y73and00!s\83notC!#@&X5wview!#<D]2wa!#6:9x!#=D_3mrd!wSD!zra:!|E$_refl!sna!{b$!sn%!~{`=!~{+2HzP8r30_cut3!#7Ee2!sjf5!wU<3nat!#EG-!sE7!#8%a;!v9%CellP2sl!#=b<mu!sC=6shift!sc>div!|o23Nat;of_num_uint!u[26!#?N$4uint01!sC27Decimal!sD%7!sD@:!sD@!t$A;!sD@2!sD@6!sD@8K!~99q!#B+=6of_na!#7qZ!z/%:cells_siz!#Cv<>pow_pos_nonneg!#4374True!#CI=:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!tT;7div_mod!sG<=mod!ua$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v{=!#7%Z9LiaTuning9zify_doneI!vq5:ZM!s1';!ue%!t1$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Bv<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#4e3!uq31!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!#G,>!sF$1!t@A=!t@0C!y}<4find!#C378eq_ind_r!#Dwcv_auipc!#N8@9bv_!#V#&!#\eB!#O'AD!#O'%_obligation_1!#RC^F!#Wj&_!t$'add_r!tTA6!sM%!#]-H4sext!v?Econc!#:Q[!wW,b!wW&!snZ!v1$ast;sf_evt_stepK!u]@5Instr5inst!}n$!v1Htree!sSQ1!#J{Y:fetch_wo!#IA=!}+%2!t0Z8is_ecallI!vFM!#cYBDecodeC:d!s-$_any!x?c8sf_congTK!u\Y>!#gg&result!#<b[!zh+6!|Q$i!w;Z=ov_read_bytes!|lA:bv_extrac!#`+>N!yyM6BvBase@le!tM%_to!yw$!#EF_6c!uA%!#Qe]le8!se^8load_u64!#6M^@!#aj&!wd%!#HRa7cell_at!#<>;3na!#kW\!t2%5csize!uj_D!#996!|,c9b_addsext!~Xc<sf_!xI$goal!#7rM6!sRHmsize04!tsc?sf_install!t{$!#6J@3Sem4core00K!sOJ1!#=CH9bvmap_se!w=d7sf!#Z,$!toD2w!{$[!#bS%6w0_lit!t8E5alu64!xFHaluop!#84d8alu_addi!z7N8!#<wZstore_ok!sfZ<write_to_mem!#8ZQ=!~Y$!#8_&!wPFlow32!#8;`4!#IR76!#IR$!#5#_!#v9&_!vp'!#7o\!sw$>!sn%!#;s$4'!|ic=sf!th&!#5%Q7!#5%M3!ttc@!#5%,!t|$!v``!wY+!#YO$!xL_!$#j%!va&!#?]_!sw$A!yE4!u`i!}E$!sqZ!#=r$8cell_up!vN[3TacA!uK%lb_of!wC&!#?t:6length!t;eu!t;-!ss]5dfact!#Uv5;ZifyClasses7rew_iff!sMB5mkrel!#VK8if!#;0&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#c|14Znat5Nat2Z9i!#g'&!#`gE8!sJF6!#]uH3!#99]:!zm%_le4!y|^?!#3M%tx_introK!sq]4ib!#bK$!y|63and01!#]d;trans!sD87f_equal!#;s;sym!#iE;9add_assoc!}>_ib!#5j\3Tac9!w%+!sk^@!#6V'frame_h!v/,5Lists7ListDef6firstn!#iS?3!sD@!#eq6!#jc:2!{ND5Psatz!{wF!sO&2!tLN!#gkI5!w>^B!#Rp'!w>%lit!st^=!#~n$!#F$$h!#sw75False!#mxG5!sJF!#3hZ!$#~$6insid!#v@<7add_0!#hW[3Tac6wds_okI!}W^wdesc!$9:[!si-1!u>^>!xI/wd!w=`;!$+=$!#Ax^3Tac;stk!z&'!#9_g8!#r6D7!t7Z!#Rj%;lit_add_lit!#J8M!#Idc:sf!#9{$MR!sqc!#f%&1!soc7sf_btgt!ya`B!#9-'!uU$por!sva=disjoint_from!#4/E1!$4?n=r30_run!$'_%!t$n9r30_join3!#J>;3app".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import ZdInitRawP ZdInitRaw2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require ZdInitRawHzP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.   (* rw_cells_app, for the     cut *)

(*     (                       , FOR G08; PROOF-ONLY, no statement changed;         's DU method mirrored, its block
                                           word for word, as in my ZdInitRaw2P): the stepper sizes a store's target cell list,
   and every list it transports, by `cbn [cells_size csize Nat.add]` in unary nat; the state's list holds the two big runs
   (CB 2804 at S + 204, CB 2880 at S + 3008: 5684 bytes). Around a walk that stores, [r30_cut DS] hides the runs from the
   stepper; [r30_join DS] carries them over the walk's memory in one transport and joins DS back. *)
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

#[local] Abbreviation mem := (word -> option byte).

Section Hz.
Variables (za zf : Z) (j0 j1 : list byte).

Lemma init2_seg2_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m S (di_s1 body pv wr wb9 ml) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m1 S (di_s2 body pv wr wb9 ml W) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 za) a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x218))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 W)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x200))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold ZdInitRawHzP.zs_st_hz in ZS, K. unfold di_s1, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* ld a4 = zalloc ; ld a3 = opaque ; lw a1 = w_size ; sd a0,96(s1) ; li a2,2 ; mv a0,a3 *)
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sx32_small (Z.shiftl 1 wb9)) by (apply shl1_range; lia).
  apply K; assumption.
Qed.

Lemma init2_seg3_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m S (di_s2 body pv wr wb9 ml W) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m1 S (di_s3 body pv wr wb9 ml W P) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 (ml + 7))) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 za) a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x234))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 P)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold ZdInitRawHzP.zs_st_hz in ZS, K. unfold di_s2, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* ld a4 = zalloc ; ld a3 = opaque ; lw a1 = hash_size ; sd a0,112(s1) ; li a2,2 ; mv a0,a3 *)
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sx32_small (Z.shiftl 1 (ml + 7))) by (apply shl1_range; lia).
  apply K; assumption.
Qed.

Lemma init2_seg4_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m S (di_s3 body pv wr wb9 ml W P) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m1 S (di_s4 body pv wr wb9 ml W P H) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 (ml + 6))) (Z_to_bv 64 4) (Z_to_bv 64 za) a4 a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x258))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 H)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold ZdInitRawHzP.zs_st_hz in ZS, K. unfold di_s3, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* sd a0,120(s1) ; li a1,64 ; ld a3 = zalloc ; ld a0 = opaque ; sllw a1,a1,s7 ; sw a1,8(s4) ; sd zero,56(s4) ; li a2,4 *)
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sllw_64 ml) in * by lia.
  apply K; assumption.
Qed.

Lemma init2_fail_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H B : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> (S + 5968 <= AddrP.img_lo \/ AddrP.img_hi <= S) ->
  ro_cells psegs m AddrP.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrP.d_z_errmsg)] ->
  ro_cells psegs m (addr! (AddrP.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)] ->
  rw_cells psegs m pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m S (di_s5 body pv 42 wr wb9 ml W P H B) ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (ZdInitRawHzP.zs_fail_hz za zf j0 j1 S) -> rw_cells psegs m1 S (di_s5 body pv 666 wr wb9 ml W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x304))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)
                a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_deflateEnd) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x2e4))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRaw2HzP ()) [] "#2VEp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q!sP%=O1S1>O1S1?!tH%S1@g003dQ!tC$4PS1A!t:$!t2&BO1S1CQ1;O2!sn'!t6$DO1S1EQ1;!s%~!u9$55S1FQ!s%H!sU$SS1GQ!uX%Hg0063S1Ig0076S1JfaO2g008=S1KQ1Jfbf?g009>S1Lg009[S1MQ1:f^!sL$:ES1N!wF1!v'$OO1S1PO1S1QO1S1RO1S1SO2O4g00:cS1TQ1Lf@g00;?S1UQ!sG%VO2Q!t'%_O2!t,$;]S1WQ1JfdQ1L!sB&`O2Q1S!sE$<bS1Xf4fJfIfHfGfFfEfDfCfBO:!t8$>4S1Yg00>PS1ZfAO2Q!tG%Bg00>nS1[Q1U!x6/\!s6$!xq$]O2S1^O2Q1[Q!s>&!yL$_O2S1`!tL$?KS1aQ1Fg00?eS1bfCQ1]O2Q1ZO3Q1YQ1ZfC!tA+D!so-!yR%A!tE+cO1S1dO1S1eO2S1fO2Q1!u\$a!wx$bfE!t#,g00@ES1g!s}&G!u8'!s%+A!t$/hO1S1i!s2%jO1S1kO1S1lO2fF!th+F!si7!s+/A!xB&m!sn%nO1!s$1S1oO2fGO2O2Q!tg+HQ!t5$I!t5&!x$$hO2fH!sM4oO2fJ!sM/i!sM5J!st$!tw4!s%5!wj$p!tp3!tt%q!t3&!skD!s%%!uv+d!su7!t%1rfJO2S1s!u&2oO2Q!tE%s!yH$@_S1tQ1Jfp!tT1A!s%'!tE+!tW5!y;$uO1S1v!tB%w!tK'xO1S1y!tc5zg00AdS1{g00BDS1|g00CHS1}g00DLS1~Q1:!tV4!tG/x!sn$20!t#221O2S22O1S23g00E2S24Q1|O1O3S25O4Q!uZ%q!uZ9!su56Q1{Q1|Q1}Q!tb63!tn7!ss%7!sp1!s|17O2S28O1S29Q!tn-:O4Q!#3Y$rfNg00ERp,2zap,2zfp,2j0p,2j1fMO5!sO+s!sO$FfS2;fBfO!tm'AQ1OO1S2<O1S2=O1S2>fLfIfK!#47&O!t:$@Q1IQ1Jf0O2Q!#6O$1fS!#4|+rO!#4|$S2?!t?+2!sE,s!sE&Q1XfGf]f\f[fZfYfXfWfVfUO!uE,3fTg00H5!uE8S!uE-4fTQ2;fHfU!u@-!vr+PO1S2@!ve,AO1S2BfRfOfQfMfLfKfJ!#6\%IKS2CQ!yu$JNS2D!#9X$O2S2Eg00JnS2!#9k%fUQ1LfU!{v$O4Q1{Q2EQ!sC'Q1LfV!xa-u!tF%GO1S2HO2!sE,jO1S2I!sh$24Q2EO1S2JO3O3fzf5O3g00KNS2!w$${f6!s7$LQS2LQ1Jf}g00MQS2Mg00NRS2N!z$:!}<2!s5/i!yu1!xi$!vK$Q!z802S2R!t''!x3'x!x3&O2fwfvfuftfs!sJ%fXO2S2S!s3&WO2S2TQ2SQ28fpfofnfmflfk!sE&QO2S2U!s3&VO2S2V!t8+fW!|D=!#7W42W!#6]$!sp$UO2S2X!s3&!zH$Y!s3&TO2S2ZfjfifhfgfffefdfcOOf{!v]4!}P12O!tA5[O2S2\fzg00OSS2]Q1;O1S2^f7g00P5S2_Q1JO1O7O3!#BR$!s+Gi202m1pB1120g00Q=Q1TQ1ZfRO2S2`g00QXS2a!#77$!wS&q!|`+`O2Q1FQ!sF$fS!}W%Yf0Q2?!v<$2ag00R3S2bQ1aQ1?g00R!yc$wg00SIS2cf1O1O3Q2]Q1>O1O3O1g00TGQ1>!s%$!s[&TaQ1JfxQ2cf2O1!zV$U`S2dQ1>f0O2O3i211bpB0121O2O2!uP'21a!uO$2O2fBO3Q!uF$VBS2e!|P2fQQ1LfQ!|m=RQ!|X'RQ!|P'!|H$S2ffvO2Q2CQ2ffvfv!tl$WJS2g!u_$O2Q!|_%wfw!sA$XR!uB$fS!#7Y+2ZO1!s4%g00YgS2h!y3&2>O2O1S2i!sD+ZkS2jg00[oS2kQ!s%'g00\NS2l!y=%!#?K$2ng00\mS2ofGQ!sR-!s%1nO1S2pO1S2qO1S2rO1S2sO1S2t!z3'uQ2nO3O2!#9X1fIO2!u+'!s;+g00^:S2vg00^WS2w!{D$4O1Q1LfP!s3$cO1S2xO2O2S2y!s8$5O1S2zO2!su-2j!ts1u!{i,{Q!uFA!s%;{!|\5|!s95}Q2{!ub-2hQ2UO1S2~!tg-n!tPZ!s%/}!tI3!tQ+3!#=q'S3!s<-2!wK12jQ2s!tV532!sX,3Q2s!sXE!sd03!t\54!sl5kQ2lO1!sqB4!sq55!sa'!sv2r!sq+35O1S36Q2r!wJ1!{r&!yd+fNO2S37!yG/!sK&!s@%8!s>4Q1LQ37Q1N!#IL$!z&3!xAc36!uc39!uv3!sA,:!|^:L!~I$3;!wwM!tQ0:!t@=<!x31!t@+K!t@%=!s>3J!s>%>!{[r!s%-3<!tt5?O1!s$AS3@!{l2!y15!#3o+hO1S3AO2S3BO2S3C!yD6Q3B!s<71LQ3C!yB9h!#5='_7S3D!t<,AQ15!tr%EO2!s8'!#PO$3F!z-331!vle3@!vKA!s$,S3GQ3!}'3!x>r!s%k3G!uFE!s$aS3H!#6I4!v+63H!sX,I!sX'!#Lr'!s$YS3J!t76I!t7,KQ!v@D!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^3KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$iS3LO3S3M!$gO~!$gO\!s%~!s%~!s%~!s%~!s%~!s%03L!zTE!s$~!s$>S3N!sKE!s$~!s$~!s$KS3OQ3NO3S3P!$z?3g00_TS3Qg00`3S3Rg00`PS3Sg00`nS3TQ!s%$g00aLS3U!s|1V!%#G1!$wy'y!$}:83QQ3RQ!t&$ajS3Wg00bHS3XQ3XQ!t&3Y!$rH;!sl'Q3WQ3Xg00bf!sd4Z!sd430!sd7!uT$!sb2[Q30!$|`5Q1ZO2S3\O1S3]!ve4!s~/g00cD!uJ7^!vN'!$t:7S3_!%8_0v!s`,`g00cbS3aQ1FQ3`O2S3!%6T$Fg00d<S3cg00d\S3dQ3JO1O1Q3`O3df4O:Q2a!%@G%xfSQ3JO4!s8-Q1LfS!sw&e!vK-LQ3M!v\0NQ3P!u/24!sk-Q3e!%:k3A!%:t,3Q!%Ll$!s$3S3fO2Q3_O4!%9%%!sz&yfT!wE,2X!yc,i!x~3HQ!%4S2!%%2'!x$+2v!%#L1QQ!%45%3gQ!%4,5{!t#&!%2p4!%&B$RO2S3h!{H5HQ!%1b;HQ!%1K;HQ!%0x@HQ!%0M@HQ!%0EFOO2S3i!%0E6!s@$j!%&%8i!%0E@HQ!%/8;M!%,^$k!ud6!%-Q1!%/\'!%-K'!t-/!%+eHQQ!%+]$lO2S3m!%+]7l!%+]:m!%+]?Q!%+X$QQ3EO2Q!%+>:HQ!%'/;HQ!%$D;HQ!%$,k!~4/yQ1LfT!~4&n!ty-L!tC&KQ3L!#5t1N!sA&!#8w$!~H:y!vN$nQ!}k$!xF5!#8]:3g!yR:Y!v6=!#7g:HQ!#7F2!#734HQ!#6hAO4O2Q!%LG${Q2MQ2Nfw!y#,!%Fe$vO!%K:'uftfsfrfqQ2VQ2X!%Jx-fjfiQ3jQ2Z!sf+fUQ!%J=%2YQ2UQ3h!%Is-fbfaOOfy!sU'!%\$62P!#5q$oO1S3!%Z&'S3qO2S3rfxQ2^fzQ!%If,f0!wg&{fV!v'&1}Q2T!#65=J!#654;!sa,!#659S!#65%!#62;J!#626!%F_+!tM/!#6$;J!#6$<J!#6$AJ!#6$AJ!#6$GQO2S3s!uU/~!sT31LQ3s!#5q@J!#5q6!#6e-!uK-!%=:4!%@U,!#6A/!t%'!#5lHS!#5l%tO2S3u!#537t!#5l:u!#5lFS!#5l@J!#5l<J!#5l<J!#5lx|!%U<$!#5l$v!ty-LQ2ofK!#5l<K!#5lA|!vN$v!#5l7K!#5l<!wq1T!|i&!ya7K!#6$<K!#6$<K!#6$EK!#6$H!va'}Q1LfX!va&w!va3L!va=L!vaB}!va$w!va8L!vaKU!va>L!va=L!va=L!vaFL!vaE!#9a$p+01@!#9d%{!#9d2zO!#9d'yfx!%]|$!sJ%fZO2S3x!s3&YO2!#:'&!#9}&Q2YQ!%^@&Q1LfY!#9u'TQ2XQ2V!#:F&!#9}&OOf}Q3rf|Q2^f~!#9>6!ty%1LfZ!xZ$!xW3N!xW=N!xWAp+01A!ul$Lf[!t&%!xa7O!xaKX!xa>O!xa=O!xa=O!xaFO!xaEg00edS3yQ1\Q1eO2S3z!%u$$Q1\O2S3{!%_N$!sB$!s?'f!%]Q&!%{y%3|!sK'!sY$}g00fLS3~g00fhS40!t&%f1O3pB0000i232HapB0123S41Q3}Q3~!si'!t'/!sF$2g00gLS43f^!%us%TQ1Zf^!s0'!s;$S44!s4'bf`!s9$!ts1Q!uY&!sR$5Q3{Q44!uF'^!uF246!ta&!u1&]!u1,!u''7!u'1^!u'38g00h=S49Q1Lf^Q3EO2S4:Q3!%w3&ZQ4:!s1+3FO2S4;!s4'DQ1Lf`!#:O-!u?7_O2S4<Q!wg,_!wg,`!uG3=!uG1_!uG5>!uG1`!uG3?Q43fe!wG/eO2S4@Q!w?/g!w?6g00hnS4AQ1Lfb!v#&B!v#%!%eF%FQ3FQ1ZO3S4CO1S4D!%{U&Lfc!sW&EQ1LQ2vQ3FQ3DQ4E!vQ&!vl$b!s6'O2!%gw&g00iOS4G!s@'!v6&!s[%H!%g-$!u%%Q1Lfd!t3&I!sG&J!sW%4J!wD0g00j6S4KQ!sN&Q1Y!u-&2S4L!sz$!s7%!sz$e!sz&M!sz&N!vU%4N!sW$!sz/]S4OQ!sN&Q4C!v0'!xs$f!sl&P!t@&Z!uW-kCS4QQ!sA'!s_+!tM%g!s_&R!sD&R!s_/iS4Sg00lES4TQ!sI&S4UeQ4UQ4Afl!xS%!wc+1]!wc&VO1S4W!s<%fm!wX&1]Q3Dfm!xg&Q1b!s2+!tA'Q4G!s:&!z]'!}:$X!wM/fn!s<&Y!wB&Y!y`0Q4K!sH&!si$]!w<&Z!w<&1]Q1bfo!si&[!w1&[!w10Q4O!sH&Q4V!w'+fp!s|&!vx+Q4Q!s;'!sN+1bfq!s9$fq!sM,SQ4T!s=&S4\eQ4\Q4A!s7&Q!vE+r!vE0r!vE-r!vE6!s:%Q!v:2s!t3&!uu&4]!v:4!sH%Q!v/2t!s^&!#6$%4^!v/4t!v/5u!v/7u!v/5v!t'&_fv!v22!s@'`eQ4`Q1FQ24g00mPS4aO1Q1GQ4aO1g00n<S4bQ1Ff1O2S4cg00nZS4dQ1F!sE$o8S4eg00o\S4f!s;&10GS4gg010fS4hQ4hg011FS4ig011fS4jQ1Fg012QS4k!s1%34S4l!u%$4O2S4mg013WS4n!tf$WO2S4oO3S4pg014:S4qQ!s_$!s+'mQ!sP%3`O2S4rO3S4s!s9'fO2O3S4tO4g014aS4uO7g015AQ!t}&Q4iO2S4vg015cf0f2Q3ag016US4wg0175S4xO2S4yQ1aQ!s9%Uf0f2O2Q4xO3dg018A!u1$Zf1O3O4S4zi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!sr$!#6X&0!uu&{!#@s%0!u[&|!uP$S4}!xD$127f0fxO1i287__arith!t%$8!sp,w!sp$!sm&w!#Ab+O3ei293H17!sX$9i2:3H16!s3$:i2;3H15!s3$;i2<3H14!s3$<i2=3H13!s3$=i2>3H12!s3$>i2?3H11!s3$?i2@3H10!s3$@i2A2H9!s2$Ai2B2H8!s2$Bi2C2H!tM%Ci2D2H!tL%Di2E2H!tK%Ei2F2H!tJ%Fi2G2H!tI%Gi2H2H!tH%Hi2I2H!tG%Ii2J2H!tF%Ji2K7__sat!tq&Ki2L!s7&!sl%Li2M!s7&!t1%Mi2N!s7&!tN%Ni2O!s7&!tk%Oi2P!s7&!u0%Pi2Q!s7&!uM%Qi2R!s7&!uj%Ri2S!s7%2!tg%S!wd,\!wd/\!wd/g018`S4~!sO%Q1Lf]!#Fg-F!#G/+Df0!#E02R!#FwJ[!#Fw=R!#Fw<R!#Fw<R!#FwER!#FwDi2T1z!|#$Tf!tx$]!{x%50f0O6!us,CQ5!ut4Q!utKZ!ut>Q!ut=Q!ut=Q!utFQ!#OPF!&#B2Q1ZQ!#F&$`!&#C9^!ya&`!&#<+51!y6$O2Q2CQ!s3&!s8%3Q2g!v`&EO!&#C%!s3$!s8%3Q4~Q1;g019>Q3rQ2wg01:FS52Q12!&3b$53g01:nS54Q53Q1UQ2<O1S55g01;QS56Q53Q55O2O3S57O!%o5$uO1S58O2S59O2S5:Q1;!{q$;f0!#Q-&!&@P7!#ri1w!#r`6O1O1S5;O2S5<O3!&'L$S5=!u?%!#S,+59Q3qO2O2Q5=Q3aQ1;Q5<O2!sG01MQ1:Q3r!y1%S5>g01<DQ3qQ59O2O6!u&%Q5>Q5<O3e!s5':!s5%g01=WS5?!sj%g01><S5@Q1DQ1:g01>gQ1D!vQ$2!v/&AQ57Q1~Q5A!#>@$5!x&%Bg01?OQ3rQ57!tD/BQ5<Q1;eO3g01@WS5C!x&&HQ2N!xL$!#Uk1!|5$O!#Un&S5!xq$Bp+01Ap+01@f~f!#p{&bO2S5E!s3&aO2S5Ff|f{fz!#VL3[O2S5G!s3&`O2S5H!#V9+a!#V9%S5I!sH&_O2S5J!s3&]O2S5K!s3&^O2S5L!#W32OOp+01FQ3r!zO$Q2^p+01G!#Vc&Q54!vo$U!y%'!&BQ4!s8'2=!y4,M!yG5NQ56!wW$N!zi%Og01Ac!t-$C!t-$OO1S5P!sL$!s7$!sk$2O3!w\$S5QQ2zQ2Mg01BOS5R!wh$!s+?g01C<!&61$5SQ2dQ1;fmO2Q5SO4!s5&wO2S5T!s8/}O2S5U!sm'!s]&Q5L!s^&S5V!sQ'!xI$O2S5W!tI1!sZ+H!sZ+X!t'&{O2S5Y!sO2fq!sN+ZO4S5[!t//DO2S5\!uX7!sd'u!sd+]!tG'FO2S5^!sO3s!sO+_!t0/@O2S5`!u9:J!sZ+a!sl&yO2S5b!t&3o!sN+cO4O4O4Q2^!wc=!s\'v!s\+d!t?'EO2S5e!sO3t!sO+fO4S5g!u4,AO2S5h!u4:I!x[1zO2S5i!t&3p!t&+j!u/%!sb%DO2!u1>Q5G!t&0Q5<O2S5k!t'3r!t'+l!tU+~O2S5m!s}:K!sW+n!sU&xO2S5o!t#3n!sN+p!w7%O4!}|%!#8&2AQ!#t=+O2S5q!~C8O7Q3aQ1<Q1EO1S5r!t4$EQ5OO2S5sO2Q1aQ5rg01CiS5tQ1JQ3!uQ$sO3dQ3!#I'%DkS5uO2S5v!#I>'EKS5wQ5OO1Q5u!sR&1<Q2Dg01FKS5x!&F{$5yO1S5zQ2dQ5yQ2FQ!s?$Q!~P$O4O2S5{!tR&zg01G7S5|!s{&{!#J=$GhS5}Q!&Zx%1I1S5~Q10Q2M!zC=!s+%pQ5o!x6%5mQ5a!|#/CO2S60!wn35^!w>%61!wP&|O2S62Q5lO4S63!sg/EO2S64!sa'gQ!zf,XQ5iQ!z-%O4S65!|<B!#4P%S66!y=&!#7u$cO2S67O2S68Q5]O4S69Q!#4;:!#8~'b!#8~%!z}'5YQ5Z!tU%:!sR2!#:q+D!#:q'O2S6!~2?!ti&\O2S6<!zb'6=!vJ&0O2S6>Q5_O4Q!#3z+VQ5bQ5cO4S6?!{1,GQ!zj%F!zj&H!#il,2i2U1tpB012U!#=<$f0O5!#B#'J9S6@Q5<Q52Q5AQ54Q5A!#@}0!#:b'!&KO/S6AO1S6BQ56Q5AQ6BO2O3S6!xw$DO2S6!&bu$!|7%;O1S6F!s1$HQ6Fg01K@S6G!#>_&f0Q2s!x|'g01LES6H!#?}$LnS6I!s1%MLS6Jf0O1O4S6KO2S6LQ2^i2V1xi2W2bsn10112V00021012W00!w-&2!wQ$M!#B]'6N!#B]3;Q6D!xW$!sB&<Q1HO1S6O!si$Hg01NLS6PQ23O1O2Q6OQ1aQ!uI-f0Q!t]$!tR5S6QQ6MO3i2X1o!tO$X!tL&22!vA&6FQ6>Q!to,Q3!s:%MO2Q!v#$Q!uz$Q6Jg01OPS6RQ2!&@\$4g01POS6S!s7%6Q!vs+!#A:%Q1zO2S6T!w#$g01QSS6U!sI,zQ25Q2lQ23Q2sQ6TfE!#52&|O!}k%|Q23O2S6V!#3[$!sA&g01R`S6W!se%O2Q6VO3e!#WQ$SeS6XQ2sO2S6Y!uU$XQ2sg01TDS6Z!v`%!sR$!uz$c!|K$zQ3c!$$e$2O1S6[!t;&;Q6TQ6[O3eO<O6!|{2!#GG$!w}%S6\g01UGS6]!x:+6!wi2!v:/6\!z0%!wz:!wR$e!sf?E!sfG!#H;$5<Q5@!|d$:Q6CO3O3S6^g01VXS6_!sD$A!s>%!u#&g01WbS6`!t;,^Q2s!tR$K!y6$WS6aO5S6b!tu0!s5$Q6FeO3Q!#HJ'I!#3>%!#65-6:Q!#4E16=Q5k!#3p'!#3_G!#Fh33!s%4!&X77!s>16A!#3W-c!#3f-!s9%!&dI3S6e!#G@%6e!#3x$fg01XoS6gg01Y[S6hQ4x!#GN%!#GF-!sq$!sW$i!sD7c!#Gd%6CO5S6j!#Gd$!v[K6M!v[:!#?G2!#?J$oO1S6k!uJ+2S6l!#7c9S6mQ3aQ!#?J'6fO2S6n!#?J&Q!#?E$5qO2Q6nO3dQ!#?5&Q5wQ6f!#?0-!#>p4!u\$O4O2S6o!#>p&Q5|!s^%6o!#>k$ZGS6pQ1J!tb'!to%!zP%6a!#4q%5~!#@4$[WS6qQ1@O2S6rQ2FQ!s4$g01\@S6sg01\iS6t!w9$;Q6if0!#;c6!s+/cQ5b!#<i%`Q5XO4S6uQ!#IY2SQ5e!#<&%vQ5U!wQ$S6w!#?D-FO2S6x!ww'!#>8,61!#=k-yO4S6z!#?GB!#A:$S6{!#=\/dO2S6|O2S6}Q5dO4S6~Q!#AH4!#?G1c!#?G1!#AR%O4S70!#?G;E!#?G-71!t11n!~$$fO4!#Ax,a!#Ax&S72!#G#%5!x6%!#4O%q!t4&2zO2S73O3!z|%2^!sN%IO4O2pB012VQ!#DZ$6mO2S74f0g01]YS75Q74O1O;!#:w%6@Q22!#?7/2H!#>f%2H!};$76O2S77O2S78Q!#;K'!#6h4I!#>Y&!#6g:!#=w%8O2S79!#=w'7:!#=w221Q77!w/$!sB%!#=o&Q6PQ29O1S7;!#=m-6QQ!su+!#=E'!tx-6>!sF,!#=E&79!#=E3Q6RQ28O1S7<O1O4Q6S!s5$!#=>-!#WE&2!v0$=!ud&U!#Y2+6Q2:Q2lQ29Q2sQ7=!#=979O2S7>!#=9/Q6W!s`%O2Q7>O3eQ!#<|,Q6Z!um&?!#<z226!#<z/7@!#<z'7=Q7@!#<z92!vy$!w$$S7AQ6]!w8+!#<u<HQ7A!xLA79!#<u>HQ78!sfG!{L%22!#<u+76O3S7BO3S7CQ6_!sB$A!s<$!t}+!#<n'HQ7C!#5D$O5S7D!tb0!s5$!#<b2J!#3b&!#3P,70Q!}`56M!}`+!}O%S7E!#90$HQ!#8a$G!#8a%I!#<eJA!#<eG2!&PX,S7F!#<R37!&Px3S7H!#<e%7!}w&IQ6gQ!#<[-1UQ1mO1S7J!#<E+!so$!sU$K!#<c5!tH$2O3Q76O5S7L!#<c/!s+/!#8C-6vQ79Q5_O4O4Q6xQ6y!#Y7$!vY,!#U+4!#<[/7M!vx8O7S7N!#<[/7IO2S7O!#<[16!|^$O!#<[27I!#<[@!uT$O4O2S7P!#<[-!s^$7PO3dQ!#<V3I!z8+!#4&%5~Q!#<F,Q6sQ!#<<'7K!#<<DjQ5i!#<<%hQ61O4S7QQ!#S{+!s+%SQ68!#;#$7RQ5m!z`$!#<9-GO2S7S!wS'!#;&,6v!#:]-T!#]mC!#=p%S7U!#<6/eO2S7VO2S7WQ66O4S7X!#>05!#<61d!#TW2!#>D$O4S7Y!#<6;F!#<6/Z!t11V!}T$]O4Q5WQ5[!sr%[!#<$&I!#3Z%6lQ!#;u&H!#;u'J!#;u37NO2S7\f0Q75Q7\!#;p/g01^aS7]!#;u0!#S]&2!#S]$7^O2S7_O!#P?&!#nX,2BO2S7`!#;A+a!t%&3\!sS+Q6@f0Q!sf$!sP,!#;h21Z!sH$O2Q7a!#8_%7`!#n@-!#n=%\O2!sO&S7bQ6]!s_+!#lx&7b!t4$!#n>&6@Q3\!tK,eQ7]g01_FO6g01`KS7cg01a3S7dQ7]!#7I,^O3O3S7eg01a_S7f!sD$A!s>%!t9+eQ7`!#n3$!#6~+K!z-6!{O/7RQ79!{>'7SQ7TO4S7gQ2^Q7[!#3K$IQ!#3+$H!#3+%J!#6~A!#lO613!s%<2!#Le-7h!#6k4i!s95j!#6~&j!y$%kg01bhS7lQ7d!#6Z6i!#l}&!#7C$Z!sA-h!#6u&^O4S7m!#6u/!u~%!s2&YQ!{}5!|\%7`O2S7n!|02!v['!#Le5!un%QO1S7oO1S7!#e>-7q!w28!#e>$!#75+kO2S7r!#7517MO2Q7r!#753k!#75Am!#75's!#75/kO1Q7s!su$!#dR%Q!#dMJZQ5Y!#4,%WQ6v!#:=$!sH0SQ6}!#5K%t!zB$]!#6Z0H!#jf'!#5K-7R!#4~+O4S7u!#6WB!#83%!#6T-fO2S7vO2Q6{O4S7w!#8E5!#6Q1e!#6Q2!#8Y&S7x!#6Q;G!#6Q/y!t11aQ6>Q5dO4Q60Q63!yG,JQ!xp%I!xp&K!#cD-!#c?%!~H$!#c?+Q6@Q6|!#c:0]!#62%1]!|0%zO2S7{O2S7|Q1!#bi'@O1S7}Q4wQ7}g01cTS7~!#3?&f0Q2n!vX&@g01dTS80!s@&g01eXS81Q2n!uf$Dg01fUQ7`!$[H$S82!$%o$]!t1%83n010!s#$201!#Ko%@Q!su&!#H9$feQ3cQ2sO1S84O2O1g01g=!sy$S85O3S86O2S87!#8&'88!#7[1fdQ7{!wj$!sA&HQ85Q1HQ1aQ!u['Q!uV,!xL/!$=c$S89!ui-!tm+89f!$+Z$!u=487O3i2Y1l!ta$YQ4~Q4wQ4xQ4w!tC/f!ug389Q!uI%:!s|;!#Mb+!s]+J!u_/!u#';!so&<!#K^%!sS,!vs%dQ!vk%S8=!sP&>Q8<O3g01h<S8?!sX$6Q1@!t~&!tv$f0O2S8@!u'0L!sw&f!sw+A!sw$O2!#P#'3!sh$87O2Q8:f0O!$6J$J!w9,JQ8;!w#$g01hXS8B!s>'fd!$0M%1}Q7VO!$hW<XQ!',;53x!sX+!$h\<a!$h\BX!$h\65EO1S8C!tU5!$h_;X!$h_<X!$h_AX!$h_AX!$h_G_O2S8D!$e\05JO!$f568D!$hd@X!$hd65KO1S8E!uS6!$hg46<O1S8F!sc-GO1S8G!t76!$hrHa!$hr$8HO2S8I!$h968HO!$hr88I!$hrFa!$hr@X!$hr<X!$hr<X!$hrlS8J!w7$iQ2nQ8;f=!#XM5iO2S8KO2S8LQ!#XP0!sc$O2Q8K!#X6%6XQ2!#do%!s1$Q6ZQ2iO1S8M!#XX+8=!#3c%;Q8!s4$!#XC%82g01ii!#8D$!#XR36|O2!#76%S8NQ6]!#7E&6!#768JQ8N!#6|4!s<$!#9D%!#9<:>O2S8O!#H2%!t#77|!t#77|!t#<!st%!#LD%|!#HU,zO3S8PO3S8QQ6_!sB$A!s<$!uL'g01k4S8R!uK,Q!wp$2O5S8SQ!tu/!s5$Q7}!#H}/L!#@u&!#@f,7xQ!#>|47n!#>|3S8Tp!#?#>!#X}<!#Hn1!#Xt613Q!'K/&S8U!#H`2!s$3S8V!#Hp%8VO2O3S8Wg01lBS8Xg01ln!#HW%3E!#HW+!s{$!#Hr+!#I5'5P!#Hm$zO4S8Y!#Hm%!u`'!#H&2AQ!#Gr/8Z!v#'Q86!#X&,8[!#Gs/8WO2S8\O!#Gs1qO2Q8\!#Gs28W!#Gs@!tr$O4O2S8]O!#Gs,!s^$8]!#m_$mZS8^!#X/1K!z/&7VQ8PO3!yM%!#=3%!#X:4!#Fq;!s+%lQ6!#jd&0Q7R!#OB$!#Fb17W!sH%79!ya$!#HJ-IO2S8_!z>'!#GG,7t!#Fz+!#W{DY!#HJ4gO2S8`O2Q7U!#J27!#HG1f!#HG2`!#JF/!#HD5HO!#HD+!t'1XQ7nQ66O4Q5\Q6w!#HA+!w@+q!#Wg'JQ2^O5f0!#Wd38[O2S8a!#Wd$8aO1O;g01nkS8b!#G_'e!#;7+7v!#@\=Y!#@\3!#;a'!#@W<b!#@WBY!#@W667!#=u4Y!#@T<Y!#@T<Y!#@TAY!#@TAY!#@TG`O2S8c!#@T1H!#=o8c!#@T@Y!#@T7LO1S8d!uS6!#@T1!#@x'!#@U'!t#/!#@DHb!#@D%eO2S8f!#@D7e!#@D:f!#@DC!$l8%!#@=6Y!#@=<Y!#@=<Y!#@=ngf>O5Q2aQ4@Q1T!#ON'3dQ8g!#7L$Q1`O2O2g0206S8h!#;O'8AQ2h!#Of%ifYQ4Sg021GS8j!sI'ff!x?,8`!|w>Z!|w5!#Ek,!|w:c!|wCZ!|w8|!z@5Z!|w=Z!|w=Z!|wBZ!|wBZ!|wHaO2S8k!|w2F!zJ9k!|wAZ!|w8JO1S8l!uS6!|w3!}C'!#Jz/!t#'!|wIc!|w&mO2S8n!|w8m!|w;n!|wA4F!|o7Z!|o=Z!|o=Z!|ooo!#J-%6ZQ8iO1f?Q!#Im4o!#Im48MO2S8pO:O7!'ii$!#U>'8AQ6P!sr$S8qO3!}P$2US8r!},&Mfg!xM,!v;$fh!v:/!}44[!}45E!sh2!}45d!}4C[!}47!#V;-!tM,!}4<[!}4=[!}4B[!}4B[!}4HbO2S8!%><-!#Vj+!zZ/!%><A[!}/8H!sO0!uK'!}+3!}P'!#;R/!s|'!}+Id!}+&tO2S8!%>778!%>7:8!%>7D!$~%%!}47[!}4=[!}4=[!}4ov!}4&8if@!}/6v!}//8pQ4SO;!$iM$!|}&M!#_=%g!#_=%Q8qO3fgg023`S8w!sh%Q8i!%2E$24fS8xfhQ3cQ3KO1S8yQ84Q3cg0263S8zQ1>Q8qO2S8{O1S8|f2Q4yO6!$zf&Lfh!t6%2g026SS8}fiQ!sj%8|f3!sR,LQ1Lfi!sR$Q8|O!'kE%3!$o7&j!s@$S8~!so$7`S90!up$FQ8~!sF%!#hE$!#W:$!$i9-26!#op5!#Ps%!'{[491O4O2S92Q1<!'sJ$93Q4~!#WR&X!'}U'Q1Lfm!tc%94Q3cf0O1O2Q26O2Q1TQ91Q9!sB$5O2i2Z1npB012Zg028aS9!ui-l!sj&7!ul$S98!'n6%!sF,1]!v1/S99g029HS9:!$kj&TQ1Ff!%1I$V!s4%Q1Fg029mQ1Tf1f0O2O1i2[1y!sJ$[!sP%S9;Q98!t4,!si-]O1S9<O2S9=!s>/8|O1S9>!wH$:KS9?!tO'!s%/L!sp0!s19L!sS&!xL$g02;1!u&+;TQ1L!u&&4O2i2\1m!s]$\!v_%S9@Q97Q9=Q!tM_9@flfl!tN%flO2Q84Q9<g02<8S9A!xU$!sx'3cQ3c!sp:6X!z_&!xm'!vx'BQ2sQ1]!z}']O2O<S9COBQ8|Q9>!s>&9!$8?&F!s=%O3eS9DOBQ1`Q1`!sc'!+1_,`Q1`!sK$EO<f2O4Q99Q!yb&Z!z,$!}+,!%0I$S9FO2S9GQ!yC=9;!sX$Z!t='ZO2S9HQ94!sl%9<O2!w1cmfm!w1&m!w1'Q9COBO<f4O4Q9GQ96!%-y'fnO2S9I!#I0%nQ8yO2S9J!{b&KO2Q2aQ!sF-!%CG$`O2O2S9Lg02<]S9MQ9IQ9K!sN/!td-3`O1S9NO2S9O!sa$g02=FS9P!s\$IQ3ap-0Q9I!w?$!s1%Q9IO3eO3!vgA9JQ9O!vLcnfn!vL&!v$$QQ8yQ9NQ!zUN9BQ3KQ3`Q3bO<S9R!yh+9EO<O6f8O4Q!vI$=lS9SQ8{O1S9T!yR&!#44$UQ3zQ3|Q41Q42Q43!%3j&!wi%rO2S9V!%=Z+4!%AA1Q45Q46Q47Q48Q!%@[$r!%9Q$9W!%:2%!zq%WO2Q!%@P1t!sO&X!%<5/!s~'<Q4=Q4>Q!%??$y!{K&Y!tf&yO2!%??/{!#tc%!sj/S9ZQ!%?=$v!t8&[!%;4%!%?#,w!sA&\Q!%?#-9\!%;;$9!v$$b!s6'O!%73-!s;'Q!%>o4x!s{&^!sl&!%BX%9_!u`0Q4KQ!sI&Q!%>_4y!sj&`!sj&a!#9d%a!%7K2Q!sI&!%>Z2z!sg&b!sg&c!%7Z0Q!s?&!%>X2{!s]&d!s]&eQ9d!%7g0Q!sB+feQ9fQ4Ap!%L{$!%:w-p+01BQ!%:z,!s7&!%:}&!s5/!vs-!s=,!%;'1p+01!+AK$S9gO2S9h!vp$!%E#0Q4K!sN,!%;41p!$zv$!sg$i!vj&i!vj3!sK,!%;:-p+01!+An$S9j!vd1!sA,!%;C-p!$nr$!sW$k!s3$!v`1!sF/leQ9l!vb&F!vb5G!vb3G!s^&m!ve+!s8'n!vh4G!vh;H!sY&o!zW&o!ve7H!ve;I!sd&p!ve&p!ve7I!ve8J!sa&q!ve5J!ve8K!sW&r!s3$!ve5!sF'seQ9sQ1FQ24Q!%?--Q4cQ!%>r'2>QS9t!%<n+gQ4h!s%$ig02?5S9u!sB7Q4e!s=9jQ!%>H41oO2S9vO3S9wg02?YS9x!sA'qO2S9yO4Q4uO7!s|B!sX%rO2S9zQ9xQ4m!s^&S9{O7Q2]Q4hO1Q!u$^!u-2!vd$|O3S9}!s9&2zO2S9~O3S:0Q!u<+26O2S:1!u<N91O2S:2Q9xQ9}!s^&O7O8Q4vQ4zpB212!%;B$!%;7$6pB!%?s'!+G#&0!vv%:3Q!+HI'rf0O2S:4O2!#Hw/1!u@%:5!u5%:6!#Hv-:5!#8r/127f!#M?$fqO!%=7$8!ss/p+01L!sv&7!sv$!ss07O2O2e!s]$!%<U$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Si2]4cstr!s4$]i2^3HB!%>E$^i2_4dHa!s4%_i2`4dHl!s4%`!v$,97Q3cQ2nO1S:8!#Lh17O2S:9O2eQ!#P/%5O2S::g02@@!#e6$:;O6!sr&98!sb%:9O2S:<eQ90Q:<O1S:=eQ:=g02AFS:>Q94Q8|fmg02BQS:?Q2d!za'!s1&58!$7g%FO1!s-+92O5S:@f4f3g02CSS:A!#3Q%94Q9FO3Q2a!#>7'!t2%O2S:B!#F}$58O2O3S:CQ2aQ3~!s+&!u-%:B!u-%9!uS$DO2S:EO2S:FO2f2Q:AQ:CQ:Fg02CnS:G!t/,!yI$1LQ9!|[&:H!#I#%LQ1]!#\k%S:Ig02DLS:J!s_$!#Dr%f0!sF$!{r$U!u7%f2O6g02DiS:KQ1FQ:IQ:Hg02EES:!#I}$Q2zO3O4O6Q:AQ3~Q:EQ4S!s2'DQ4Sf0!#tG$O4g02EhS:MfmQ94Q:BQ:@O4eO7g02FiS:N!wJ'!s>$g02GnS:O!#`3%!#H~&4O2S:PQ8qfnQ:@!s;%2WO2S:Q!#[c2b!%AGJk!%AG=b!%AG<b!%AG<b!%AGEb!%AGBS:Rf0f@!#Uv;o!uo&SQ3cQ39O1S:T!xj$fo!vF&U!#4f%LQ:U!#VC+:S!#4@$012Z!#OG&LQ:P!zZ&V!#Uy1!%X2%!#Uy+:W!#Kn@:V!s`+9<O2S:X!#QB$!#L$`Q:PQ:X!#Lmf9Q!#P4,!#S9%!#Rw,9E!#PH%:W!#R]+!vi+Z!v~%!#7G$YO2S:Z!#R]F9HQ:U!sa%!v2%[!u@cofo!#O/%o!#RU/S:\O<f6O4Q:Z!#RX/pO2S:]!xF%fp!#RX$:^!xA&_!#RX$!sF-!#RX-:`Q9MQ:]Q:_!sI/9NO2S:a!yF%9P!sG$]!#R>%:!$+Z$!s1%Q:]!#R>E:^Q:a!v5cpfp!v5&!uf$b!#R>&!#Q]3:O4Q:`Q9TQ!#QE4!%\q%!vV%t!#O]-4_!#QB@!#Pg%!sT&9XO!#Q80!#Ot%!#Q-@{!tL/{O!#Q'0}!#G\/!sg'A!#O;+!#Pv&9`Q!#Pl/!#No$O2Q9a!#Pa1`!#Pa7!#O&&:cO2Q1YQ:c!#PW4b!#PW49e!u1%9e!#PB4d!#PB7|!#Oc$:!sD&!#P?0:d!#P?7}!sZ&e!tr&fQ:e!#P?1!sB+geQ:g!#L[%!#Nd&!#L[,DQ!#L[1!#NJ$O2Q9i!#LK3!#Nf&!#LK3!#Ni%:h!vK&h!wm0!#LK%!#Ns&!#LK,9k!vM&k!#L>6!#NZ&!#Ke&9m!#L14G!sJ3op+01H!#K|4!#N>%:ieQ:i!v-&!s:'j!v10I!v13!#N;%:kO2Q9p!v4,S:l!v7&!sH'm!v:6!#N>%:n!v:&n!v:0S:o!v=&!sN'p!v@1r!v@&r!v@0S:q!vC&!#NL%:r!#O^2!#Gm$!vP-S:s!vS&!#H0&t!#Oa2M!s?&u!s3$!s_,v!vf,!sI'weS:xQ:wQ!#Og?!#MD^p!#M>&VO2S:yO3S:z!#L@/!slA!#MX%p!#Lm'!#LkLQ4{!tD$!#DC$!uf%{O!#?3'{!#E<$4{!wV&!#LC'OO!%bo$!#LA3N!#@:%|!s}'!s;%!t$%}!t$,}!t$%:|O!#LV~!#LVl!s+$]!s+$^!s+$_!s+$!#L7,:QQ:TO2Q:P!u\,PQ:8O2Q:Q!u\$Q::Q!#Kw,!sZ%!$2q$:R!$2q%!sd':V!s\'!#vv1TQ2cQ:P!#vo%!tD$RO4Q!#Gf'UQ:UQ8qfoQ:@fp!#yo-g02I:Q1>Q31p,2j0O3O2S:~!#F62!$%R'o!#GM,!s;'p,2za!s>:!$8--!#G+/|p,2j1!#F|4S;0!s/'1f1fQ!#G#7fq!vA$?O1S;2!zg%p!#Ft$;3!w/+;3!#Ft'fq!#Fs7U!#Fs$;4!#Fs-:Y!#Fl,;5!#@D@;4!sY$[!#FbhUQ:[Q:\!#El95O4Q;5!#El+!ua+Z!uv%!|]$;6O2S;7!#ElI;3!#CR%<O2S;8!#B]f:b!#Ee-;9O<f7O4Q;7!#Ee/qO2S;:!x;+8yO2S;;!w:&<!#Ee$!sF-!#Ee-;=Q9MQ;:Q;<!sI/9NO2S;>!#Ee';:Q;:!#Ee%;:O!#Ee&!s=$!#EeE;;Q;>!v-cqfq!#Ee%!uf$?!#Ee;;O4Q;=!#Ee8!%{E&!vV$uO2S;!&-`0w!#<?/!#>6&!#p33u!#Ak$;A!#Ey-;A!#Ey-9]!#Eq@|!tX/|!#Eq1~!tU8A!#E7+!#Eq'bQ!#Eq'9cO2Q:c!#Ei1b!#Ei4!#E/$YQ9e!#E^4d!#E^41b!#Dj&S;B!u%%;B!#Ei3:!#Ei5!#Dg%!#E_2e!#E_7~!vr&C!t9&DQ;C!#E_1!sB+EeQ;E!#BW%!#Dw&!#BT,!&2m&1]Q9jO2Q:h!#EU3!#Do&!#BA,!#Do$YQ9k!wD0!#B1%!#Do&!#B--n!v+%9n!#EH6!#D|2!#B$$H!#B$2!#A}%H!sT29pp+01I!#ER4!#DM%;FeQ;F!uy&I!uy5J!uy-qO2Q:!#mu4J!uy6r!uy&r!uy7K!uy5!#Cq$!#D2%;G!y4&G!v-7L!v-8M!v-:M!sT2!t7%!#@u%;H!s3$!v;5!sF'IeQ;I!#3h%!#E#1g02IYS;JQ1FQ!&,v$2O2S;Kf1g02J7S;LQ1FO1O4S;M!#EP+!#n47Q!#n/flO2S;NO3S;OQ9xQ!&-L%!,9@%2S;P!#kqH!s|$;PQ9vO3S;Q!#n2/O7S;R!#n2_!tj&!t3+|O3S;S!thOSQ9~O3S;T!th2!#m^Bi2a4__x!#?U$!xx%!#mo0!v^$Uf1!#6J%Lf1!#n'$;Vf0!#;%$W!sV,1!sV&XQ1Lf2!yC&Y!sa'Q;YQ2zO2f1!#6z/127!s+$a!#Hg$Pp+01QfxO!&+1$!#Hn+!sC$!,9U%!s3$O!t/&Z!t/,Z!#g=$+01P!#He~!#He~!#He2fpQ;2O2Q!#dQ0:8O2fp!#Hc8fp!#Hb%;!$d{%!sb+;4!sZ&!#Ha1UQ2cQ:U!$@R&pQ;1!#H`-VQ;3Q8qfp!#i>$!$`?+RO!,5j%;[!#Gu'fe!#H&,fs!s3/t!s3/u!s3/v!s3/w!s3/!$xo-fy!s3/z!s3/{O1!$D@>S;\f2f`!#ho:!uH,S!uH+]Q!#hr&q!#H|%^!y~,^!#hr+;]!#H}6;3!#H}%_!#H}-;6!#H}-`!#C\A_!sY$8!#H}g;3Q;8Q;9!#H}96O4Q;`!#H},!&OE,L!&B4%O2S;a!#HzJ^!#Fg%!$;<eqfqQ;?!$;508O4Q;a!#Ht%9!$C3$Lfr!#Hj%b!w#&c!$;'%!sF,!#Hj/dQ9MQ9VQ;c!sI/!#Hj$e!#Hj'9VQ9V!$:i&!%f{$!s1%Q9V!#HjFbQ;e!uycrfr!#Hj%rO2!#Hg;<O4Q;d!#Hg8!&DD$!xA%fv!#G51x!#?t/!#>3&!#gU1[!#HZ-9[O!#gU1^!#Fj/!sj'!#Hb0}!tS/}O2S;f!tV/p!&\<$!#Hh8b!#Hh2dQ!#g[/!#Gh&gO2Q9e!#Hs1d!#Hs4!#H9$YQ;B!#Hs3:!#Hs5:f!u/%:f!#Hh4e!#Hh4!#Gp'h!#Hk1!s?&!#Hk1!up%!#Hn$i!s`&jQ;i!#Hn2!sB'keQ;k!#Es%!#H8&!#Es,FQ!#dD1!$Ga%2Q9k!#E}3!#HG&!#E}-!#d-%9!#d-0!#E}%!#HG&!#Hx-o!v<%9o!#Ep6!#HJ2:k!#Ef4!$4~2:np+01J!#EY4!#eQ%;leQ;!$8#&J!uy5K!uy3K!uy+r!uy4K!uy5;GO2S;m!y8$G!u|7L!u|5:u!y:&u!u|7!#H@2!te%!#Gx&n!v15N!sW2!|/%!#A'&o!s3$!v>5!sF'peQ;p!#3u0{Q4ag02JUS;qg02KAS;r!$P;$KjS;!$8,$rO2S;tQ!s?$Q!s:&mO2S;u!s4'lO2O3S;vO3g02LSS;wO2S;x!t,%Q!s/~!s/5q!tv1tO2S;y!s:1sO2S;z!s4'pO2O3O3Q;wO2!sk4!s`+z!si1qO2S;{Q;vO3S;|!sf+S;}!si'}!#Ls&!#?a6!s$/!#k<'!#M6$!#M<-4O2S;~f2Q!#M7'f1!sA&3O2O4!#MBv!#L6$!$;zI!$;o$!#MF'S<0!$;o-!#O#s!#Nf$5O2S<1Q;NO3S<2!t|T<1!#mh+!tyv!#On%!ty%!,71%2S<3!#NwHm!vn24!tsy!vU%!tcP!vU~!t`,!#T$I!w&%!t`N!uVA!#Uk$ZO2S<5g02M?S<6!wK/!t,a<5Q<6!t{,!tya!{n$<3Q:yO3!#U+/S<8!$ExuSO2O3S<9!t>$S<:!wj$!#W&H!#Vt$<9!#Vt,!s$1!#W&@!#Vz$i2b4__x!%Jp$bi2c4__x4!s4$cQ!#:f/gQ1TQ;V!$F'-1O2O!,fP,4!#W-$<;!sJ/4!sJ13!#Wn$<<f!$`~$f2f3!sH16!,j8$5!sE%3f6!sE17!sE/Q1Lf5!sx&=f!%v_$1YQ1Zf6!s0+9!sP+9Q1VO2f7O2S<>!#Q?-f8!#Q4$<?!#|9$<@!sU&]O2S<!,o~'Q<A!#yt$<?!#GS2!s+J!#Yk'!s+$b!s+$c!#Yw$Rp+01Sp+01Q!#Rv'2!':=$vfwfxfyf|p+01@p+01BO!#YB$8!#SU721O!#SU%<B!#|=-P!uG&!,q+'Q<C!uG&BO!#|=~!#|=~!#|=2;[!#V@$!#x40:8O2Q;[O!#|=8;[!#ZY&\!#ZY%!sd';_!s\'!#ZZ1VQ2cQ;3!#|=&;[Q;\O4g02MfS<D!#Z`%WQ;^Q8qfqQ:@!%|8$f3fTQ4yO;!,ls$!ss&W!ss$^!ss'!sP$O4Q!sn+X!#Sm%4O2S<EQ8qfrQ:@!&;E$f4fV!sx5XQ2cQ<E!sx'!sP$!tm$O4S<FQ!&^C7s!&j'$<G!&^F7s!$'#$<HQ!&^I-<Ip+01Y!s'$!sL%!ts%JQ8qfsQ:@f5fD!#[F2!$1u+Lft!sW&KO2S<L!zU'K!#[/'S<M!sM%3`O2!~h'!sg&Lft!&`'$<K!wt%<M!#Vd%g02P=S<NO!#[j5<J!#[j$<!$j[$S<P!~f,!&sY%!#[t+<Q!#Vf@<O!s`+9<O2S<R!#[~g<JQ<R!#Websfs!#We%s!$CG/!#\{99O4Q<QQ96Q!wN&!wf&!#ND$S<S!#\sI<K!s^%!#\sftft!u9&t!$q12;O4Q<S!#\z%;!%;1&u!#\z$<T!x,&U!#~f%!sF,!#\z-<VQ9MQ;@Q<U!sI/9NO2S<W!#~f+@Q;@!#~f&!&,f$!s1%Q;@!#\zE<TQ<W!v$cufu!v$&u!#\z=?O4Q<V!#\z59YQ9Z!#\K3`!#\K/`!#\K-;g!#\C?p!$j;+!sV$!s6$O2Q44Q9h!s^1A!#ZI+!#\4&;CQ!#\4';hO2Q;D!#\%0!#ZN'!#\%-j!#=i$;j!#\%3!#Z@%!$n/4!tu%3EO2S<!$G_$S<!#p#%<Y!#\A3!sI&!$Dn1p+01B!sj&!'/t$!#\K1!s<'!#\K4C!s]&!#`S%<[!#\H1!s?&S<\eQ<\Q:jQ:lQ:mQ:oQ:pQ:qQ:rQ:sQ:tQ:vQ!$>J$!#Yq$M!#Yq4NQ!#Yq';nO2Q;H!#Yg3N!#Yg5oO2S<]!vv$!$jN7O!#Yg4!#X`$!#?3&!#i%%<^!#Yt6P!#Yt7Q!yO&!#Yq2Q!#Yq7R!s<$!s0$!#Yn4!sC%S<_eQ<_p-0Q!$AbA!#J|[!#I},`!#I}Ag02PZS<a!t9X!$B\Ss!#Iu'g02Q>S<b!sZ7f3O6S<c!#z8Fd4__p!'%s$d!vp&!#Go$0!#<k/ZQ:!#HR%:6Q1Lf1!#>|%dO2O2f!#GE-!#Fs&df0!#=S-p!$?;$WO2S<e!s6+!x=%f!#CB'<f!$bO%`O2O2Q<N!xy%!xk$@!#zK-!#?;,p+01S!sp&g!sp,!'g2$S<h!sI+!#?:6!s@%!te%iQ!sf'<h!tP/!#GQ~!#GQ~!#GQ'!vK+<JO2S<j!vA'JQ:8O2S<kQ<G!v71<H!sR&l!s4$k!v,2!#Gz-2aQ!sx%<O!sm1<lQ<P!sZ,g02QbS<mQ<I!#Bs%3eO:Q2CQ!#E+%!#FJ%YQ2cQ<J!#FJ%O3Q:A!tc$!#>V$!#@3%ZO2S<nO3S<o!sC+!sA&oO2S<pQ<pO3S<qQ!$iz$3~O2S<rO2S<s!#>b$!$j@-!s?%tO2S<u!sQ$Q:AQ<oQ<sQ!$hu$<nftg02RfS<vftO1O4!sH$qQ<!#s9%Q<p!s\%!t:$Q4SQ4SO4S<wO4!sR&uQ3~!sG&<t!$iI+<rQ4SQ!sN%S<x!s]$O4g02SGS<yft!#Hi1ftQ<p!#I#7u!-$d'u!-$d0Q1{g02TIS<zg02ULS<{!$nK&Z!$nK'1o!$nK4!t5%<zQ<{!$nf3!sQ4S<|Q24Q<z!#ev$S<}O3S<~eQ<~g02VOS=0!uA3u!t{%!-'-;v!uH+v!-'-1=1p+01[!s'$!#D5%4O2S=2Q8qfuQ:@Q<}f7f0fSQ4yO<Q2CQ!sY&!yz&[Q2cQ=!%D=&O3g02WYS=3!#N?%\!s'$!%Dh%v!%}#&=4Q8qfFO6!''o+\!sv&\Q!sC$!w5$!sl+]!s'$!sl&w!sl+5Q8qfT!sl/]!sl&]Q!sC$!t_&XbS=6!sH&^fzQ!$%w-ZO!#UH%=7Q1Lfx!uv&8Q8qfxQ:@f:fjO:!-;g$!t'&^!ui$8!$,T&zQ=7O4!sB&_!ts&y!ts&!#PT%@!{B$!&$<$=9!|s$@f0!sZ&`!sZ&z!sZ/!'-q&Q6@!$OD%|O2S=:Q77O2S=!-Mx$!%sJ2f2!&jp-@Q80!s8$81Q2s!&Nn&8O2O2S=<O3!%tV=0f2!tc&}Q3cQ31O1S==!tk%!ss$2!tT$>O3S=?O2S=@O!&-j&=A!&-j2|!&T0&!sA%!&,MAf!&?`+f}!&V5$2Q!t8%B!u$7!tI,!w&%Q80f1!tK/!si%S=C!sl&DO!&,V+f1!u]&|Q!uU%S=E!sM&FQ=DO3Q!&,N$=?!&,N+!&,D,f3!se&~!se+G!se$O!&,A2=@O2Q=B!&,A2f1Q=C!wx%8B!s6$f|Q!$2C$!$U>={O2S=HO1S=IQ!$T@'=JQ31Q3]Q2sQ=Cf;!v+$!%|\/3]O2S=KO2S=!%Od2!sc$O2Q=K!&V-53]O1S=!%|T,=E!va&;Q=CQ=E!&Uq9=:!&Uq+=NQ6]!xx'!%|E5f1Q=N!zy2!s9$!zgA=FO2S=!%|?8f1Q=;!sy5;!sy<=!%|9,=:Q7BO3S=PQ6_Q=:!&U}07}Q8R!t1&P!w7$<O5S=QQ!tY/!s5$!%{{2c!%t3<!%sc08_!%t?,p!$7P$S=R!s;2Y!%s?+!&yR0y!|E$5SO4S=!sX0!xr$T!%ty8=!'0['=UQ79!sE2p+01M!sG+V!%w+0_O2S=W!uA9!sK+Q!sd+!'1b%!y9$S=Y!sR6O!sR+Z!t6/[O2S=[!u59!up%z!up-\!s_,UO2S=]!t76!'+{'=^!%xxG!s_+R!%x7&!tL/}O2S=_!w\4p!$C$$!sV$O4S=`!s=,\O2S=a!uH>!#4t%!%yR/!sd+VO2S=b!t<6!'6J'=c!%yz?^O!%yz:!v{7v!tQ,7n!tD6N!tD+d!tt/ZO2S=e!t#?x!uR6TO2S=f!t46!'6/'=g!%-?&S=hp+01aQ!&%~$`Q2^f2!&+|S!&^x'!&,<7A!'DA$=!&Nc,S=j!%[P2!s$3S=k!&,6%=kO2O3S=lQ8XQ6h!&N`&]!&,/+!st$!&,/+!&_8-=!&O>&76O4S=!&N{&!um'!xG&!&sw07oO1S=!-M|+2S=o!v<'Q=?!&,<,=pQ!&,<-=lO2S=qO!&,<08ZO2Q=q!&,<2=l!&,<@=!&N1'=!&O'&zQ5|!s^%=rO3dQ!&,7/f2!#7&&_Q7BO3!#6^$!#<q%!&,4R=gQ=f!yn%=eQ=\!yv/^!{X3SQ=!&+5%79Q=!&,>1`O2S=!t='=`Q!}j+=UQ=bQ=!'=&H!#7h/!{b&~O2S=tO2Q=XO4Q!#7C:!#AK-!~j9WO2Q!#7>-!~L6_!~LPw!~L0=ZO4Q!#6z'=SQ=]Q!#62&!&,s$b!x#&8Z!&,s'a!&,s:=pO2S=u!&,s$=uO1O;Q8b!#FB$}!#A9>=:O1S=v!#A/,wf<!%}N$;f!#T=$!#F3%dQ=!'Mp$!#XS'8hQ1Jf3Q=GQ29fFQ4SQ8j!s9$f~!tB@_O1S=x!tB-y!#BK%7?f=Q!#B,4y!#B,-!%tt$=MO2S=z!%tt/!tY%7;!#?v$rQ1Jf!vg$@!t[@tO1S={!t[-|!#D$&9f>!t[6|!t[/=z!%lH0f4!#FA$!tE%!#IZ%7;!x+%@Q8w!sf%Q29O3O4Q8xp+01AQ;2Q==Q3c!%C-%7;O2S=}O1S=~!%l72!sW%!t$$2Q8}p+01B!sf&=~!%l82!sD%==O2Q=~O!%l;1p+01C!sC$S>0O2Q!%l9'>0!sD+!&y^$O1Q92Q!%kH+s!$R_1p+01F!sp&1!%kK7>1O2S>!#u\5!sc%E!sc&3!tu$S>!$tT/!sI'2H!u=/S>!$t^A>4!sc/!sE-2HO1S>6O2S>7!s>/=~O1S>8!#v4d>3Q>7!skbp!'Yd'!wv%p!'$@%==Q>6!%bdR1Q2H!xe&!x?$<S>9OBQ=~Q>8!s>&!un$!xm%!s=$O3eS>:!#w@02O4Q>!$w<,>!$`e&!zV'!t,%S>;O2S><!#wNI>1!sd+>6!wCd!so$!st%!vV+F!vV+>9!%ie'><!$wL-p!&qI%>!-b8$!t^$GQ;2O2S>!$vg$S>?!#`-$!sI1!$b/$!#wm$>@Q9MQ>=Q>?!sL3!tt-lO1S>AO2S>B!#x$'>=Q>=!#x$%>!&MK$!s1%Q>=!#x$E>>Q>B!vWf!%]-%!vW+!v0$CQ;2Q>A!z2S?Q1!%r8%!vB$O<S>D!%ix6>@Q9SQ=}O1S>E!yd&!~c%F!$W+1p!$Nj+!wz+JO2S>GQ44Q;m!#x=0!$xd2!sd%3EO2S>H!#yf->HO!%it2p+01L!sR&I!#x4/!t+'!#y{3!#s:$S>J!tj,QO2!$WF2S!#u1/!s+%S>K!%j$$p+01N!tD&L!#zH1!sD%O!sD&MQ!$Wc->!+$5%>NO2Q1b!s6'!#zh0!s;&!%j-4p+01P!s~&O!so&PO2Q1YQ>P!#{$3!sI&!#{$8!+Q3$S>Q!sm&R!w&%>R!#{$3!sI&!#{$5R!sj&S!sj&T!#{'1!s?&!#{'5!+Ck$S>U!s`&VQ>U!#{-1!sB+WeQ>W!#zb%X!#zb4YQ!$UU1!+$_&!x5&!s5%S>X!#zy3!s@%!%=r5!+%o%>YO2S>Z!v|$!+%\3!sN,!#{-5[!sg&!+%W%>[!#{-6[!#zX1!u4%!+5O%>\!#{14\!sW2!t:%!+$2$S>!#gO$!#{44!sF'^eQ>^!ve&]!ve5^!ve3!+7i$S>_!vh+!s8'`!vh4^!vh;_!sY&aO2S>b!vh$a!vh7_!vh;!+8o$S>c!vh&c!vh7`!vh8!t7%S>d!vh5a!vh8b!sW&e!s3$!vh5!sF'feQ>fQ!#~sW!$y$\!$Rk+!%i,x!#>K$gO3S>h!$z4$>iQ9xQ!%hoI!%hd$>h!$J6,!%BwJ;U!$I1$!%hP5!tc%!&3n$!#Ex/jO!#~k1!$FN$!x$$JO!%hP9d!sv&k!sv5kO!$Ea~!$Ea~!$Ea2>3Q84!uT23O2S>l!%h%+7<O2S>mg02Yi!'BJ$>n!$Eq'>4!sb%>lO2S>oeQ90Q>oO1S>peQ>pQ:>Q>1Q=~p+01FQ!%gz'!vy%q!s4'IO2S>rQ!%h$7>sf4f3Q!%g{'>1Q>;!%g{1!t1$O2S>t!#F,+IO2O3S>uQ!%g~4>t!u'&2O2S>vO2S>wO2S>x!%g~&>uQ>xQ!%gy'>!%oD$!s1$;!~5&y!t8+1LQ2!$i@$O2S>zQ!%gw-:{!z~$U!u+%f2O6!#}t%>zQ>yQ:!#H&'Q1]!%gi/>w!#}F+>v!%gi/Q:M!s\%>1Q>tQ>sO4eO7Q:N!w0/>s!$}>&f;!#F&'!#NH${Q7;!s6%>s!u8&!#pD/!sB$!%F/,8!&I33y!&I33=I!sk2Q!&I32p!#Q'$!&I6@y!+oX;p!'fv$O!%hk3y!&I@<y!&I@<y!&I@Ay!&I@Ay!&I@Fp!'rp%>|O!&FE4!sC&!s>4!y{$|!&IR@y!&IR3={!uX6!&IM1=x!s/'v!sw6!&IMG!x3%3!uK$}O2S>~!u87>}!uN;~!&IPC!$?V%!ul13!wZ'!&IP:y!&IP<y!&IPm?0f0fM!#Xy7!|_%8yO!$Wp&H!||%?!%56'Q?!#Y6+!|q'!#Y&3>{!#4w$?2!#Xu4G!#Xu2?!#PJA?2!sc/>6O2S?4Q!#XUg{Q?4!#QLl>C!#Ts,!#Wb%!#WH24O4Q?3!#WH+?!#WH2H!#9K$?5O2S?6!#WHI?!{<'H!v>&!#Z{fH!sw%!#Sr'H!#WK/S?8!%/~%?6!#WN2IO2S?9!yh,I!#WN$?:!x_&;!#WN$!sI1!#WN-?<Q9MQ?9Q?;!sL2>AO2S?=!#W>'?9Q?9!#W>%?9O!#W>&!s=$!#W>E?:Q?=!vJfI!tl%!vJ+!ux$>!#W>%!#VU4:O4Q?<Q>EQ!#VB7!%cu&!vn'L!#TV-;H!#UA2!#VG0!#Uf%!sT&>IO!#V:0!#Tg%!#V,CS!tR2SO!#V&3U!#LC/!sp'A!#T1+!#Ur&>QQ!#Ue/!#Sb$O2Q>R!#UZ1Q!#UZ7!#Sr&??O2Q1YQ??!#UM4S!#UM4>V!u7%>V!#U54U!#U5:T!#TS$?@!tA&A!#U51!s?&!#U55U!s`&!%0?$S?CQ?B!#U51!sB+DeQ?D!#QN%!#SW&!#QN,[Q!#QN1!#S=$O2Q>[!#Q>3!#SY&!#Q>3!#S\%?E!vT&E!wv0!#Q;%!#Sf&!#Q;,>!xg&>]!#Q-6!#SM&!#PU&>_!#Py4^!sJ3ap+01_!#Pl4!#S1%?FeQ?!%P\&!s:'G!v10`!v13!#S'%?HO2Q>!%Vt,S?I!v7&!sH'J!v:6!#S-%?K!v:&K!v:0S?L!v=&!sN'M!v@1!%uq%>!%uq0S?N!vC&!#S<%?O!#TN2c!v8%!%o0,?P!vS&!sA%S?Q!#TQ2!'@a$S?R!s3$!s_,S!vf,!sI'TeS?UQ?T!#4r%!#TZ2!%Pa~;P!%$U$?V!$ws/!saA9w!${q/O7S?W!#U=`sQ!%P8->gO3S?X!tZH!s[%?X!#U_$?YQ!%P8P!s+$!w|%!#U;'X!$Ty$TQ:3!$wi$S?Z!sB&<dQ1Lf2!#>+%[!#A['?!#_,%?\!%Om@gp+01fp!%5;&!%Op3e!$eV%!s3$f!t5&]!t5,!}}%!sP$O!#U]~!#U]~!#U]1p+01F!#F;$>!%u9+>{Q84!u`%F!u`$Q>mQ!#UQ,!s^'!$#$$?!/Ip$!sh,?!s`-!#|5-;Q2cQ>{!#|',FQ?0!#Qd'<Q?1!#QW%HQ>s!#Fz+WO2S?^!#LU2z!&:?Ip+01D!&:B=z!&:B<z!&:B<z!&:BEz!&:BC?_f1fG!#|p>H!uu&`!%PI&p+01I!#K$%a!zZ,a!#}8+?`O!#J~5?!#Xw%?b!#J~-?5!#Jt-c!#D$Ab!sY$7!#Jgg?1Q?7Q?8!#Ik95O4Q?c!#Ik,!ub'!#Ik&I!}V&dO2S?e!#IkJa!#G<+6O2S?f!#FGl?>!#Ia/g!%rW%?e!#Ia%>G!|I,J!#IT%!$`G$S?i!#y|%!sI0!#IT/jQ9MQ>GQ?i!sL2!#IT$k!#yl+GQ>G!#yl&GO!#yl'GQ>G!#ITFhQ?k!v3fJ!tl%!#IT'JO2S?l!#IT;;O4Q?j!#IT;!%hA&!#H$&M!#H$$<]!#89'!#IL5!v@%M!#E9%m!#IY-?m!#IY->N!#IQCT!tO2T!#IQ4V!#AE/!sp'A!#Ho+!#IQ'SQ!#IQ'>TO2Q??!#II1S!#II4!#Hg$YQ>V!#I>4U!#I>41b!#HD&S?!%oY%?!%oY3!#Hg43D!#H>&!#I92B!#I9:V!v~&o!t<&pQ?o!#I92!sB'qeQ?q!#F1%!#HQ&!#F-,\!#F-+>\O2Q?E!#I/3!#HI&!#Es,!#HI$YQ>!+vC3p!#HI,!#E`-!#5U%>`!#Hz6!#HV2!#EZ$_!#EZ2!#EW%_!sT2>cp+01`!#I+4!#H#&reQ?r!uy&`!uy5a!uy-dO2Q?K!uy4a!uy6!%xl%>e!uy7b!uy5!zp%!#Gd&s!y7&s!v-7c!v-8d!v-:d!sT2!t7%!te%S?t!s3$!v;5!sF'ueQ?u!#3t%!#HVT!#G,a!&8l$!#FwI!#Fi%p!#FiX!#FP'!#tn'WO2S?v!%:n$!#FX&?\Q?v!#FN>hp!#FS&P!#FN3!#FD+!t%$w!%;q-g!#<%%xO!#>E'!%`=$Q?w!#FW~!#FW~!#FW2Q?^!#Ah$!#e]084O2Q?^!#FS8Q?^!#FQ&_!#FQ%!sd'?b!s\'!#FO-<Q2cQ?1!#FO%Q?^Q?_!#FM'=Q?a!#FM%I!#FM$!$JB+iO!$j0%?y!#Dc%1}f!'Cq+1}p+01K!s62L!s62M!s62N!s62O!s62P!s62Q!s62R!s62S!%ofA?zf2fF!#F;:!uc,j!uc+{!#FC-J!#FC%|!wf,|!#FC,{!#FC7a!#FC%}!#FC/d!#FC-~!#@oA}!sY$f!#FChaQ?fQ?g!#FC96O4Q?~!#FC,!ub'!#FC&J!$jX&@0!#F@J|!#D$+!$AOh!#C0%?l!$AE08O4Q@0!#hu2KO2S@1!w>%!s6$!#FG$@!wC&@3!#FG$!sI1!#FG-@4Q9MQ@1Q@3!sL2>AO2S@5!#FG'@1Q@1!#FG%@!}=$!s1&Q@1!#FGE@2Q@5!v=f!&/m%!#FG'KO2!#FD;<O4Q@4!#FD;!%4Q%!vk+NO2S@6!#Dv+<!''1A!$>?&!sT%>LO!#hu1O!#DI/!sj'!#FJ3U!tU2UO!#FJ3W!#?-/!sp'A!#Ep+!#FJ'UQ!#hu/!$<:%@7O2Q>V!#FU1U!#FU4!#Es$YQ?n!#FU3!#Es'!#FU,?!%OD%?C!#FJ4B!#FJ5!#EO%@8!#FM2o!#FM:W!#FM$@9!s`&:Q@9!#FM1!sB+;eQ@;!#CR%\!#CR4]Q!#eU1!#Ew&Q>]!#C\3]!#C\5`!v:%>`!#C\6^!#C\4>!#S&%>a!#CO6!#F%2?H!#CE4!$;#2?!#fO$!#C84!#fb%@<eQ@<!uy&a!uy5b!uy3b!uy+e!uy4b!uy5!#Eq$YQ?s!uy7c!uy5?!$E5%?R!uy7!#Et2!tb%!#ET%@=!v-5e!sW2!|+%f!sW&>!s3$!v;5!sF'?eQ@!#4-1!%m6'|!%l_$@@!s:&!s/~!s/=!%ng>!%qg'{Q;u!#>2&!u'&A!so'A!%ndZKf!s1+~f3!%n_+O4!&<o}!%js$BO2S@B!&;|$@CQ!%lnR@B!#Ij'Q!%i?u!#ly$!t`,!%oyz!up%!%l1O!up~!up,!t`,!%n{z!t6%!uC+!vEG!#p{,Q!%l:d!tI,!srB!%mPD!%k|a!%kX$!#RQO!%kXa!s+$!0@>$!%kH6<<!%j|-!%jZ12!#Dw%!sG,2!sG-<=!%k;+5!s>/;!%k4+!%ku15!%k4$7!sv&Lf7!0VO$!se&YQ1Zf8!s0+7O2Q!%jx'!%jc&2HO2S@D!sh'Q@!&QQ%!%jcvhp+01jp+01i!%j++I!#q]$Mp+01Np+01!%QQ$p+01Qp!%Jj&Wp+01Y!%ju@!'{/&S@E!#V&-h!uY&F!uY,!&1T%@EO!#V&~!#V&~!#V&3y!#V&%!#p_/!#V&$yO!#V&9y!#V&&z!#V&&!sd&?}!s\'!#V&-=Q2cQ?a!#V&'yQ?z!%i}&f>Q?|!#V&%JQ>s!%jm'F!%is0f>!sk$|!sk'!%jj/f?!#Ma'==O2S@G!sx&KQ>s!%jm'!sx3?Q2cQ@G!sx'!%jj%Q!%je9!su%3`O2S@H!%FE6!sG%2WO2S@IQ!%jk-@Jp+020f@!sL&L!tt&K!tt&LQ>sf5!#VN4!#D:'!#l=&!s]%LO2S@M!zQ'L!%jq+@N!t/+!%R`:L!%jw$@L!wv%@N!#QS%Q!%jr8@K!#Vs$@!%jr%@!%jr+!st&!$B;0@!%juA@O!sc/>6O2S@R!#W5g@KQ@R!#RRe!v^'!#I=&L!$?m/!#X;99O4Q@QQ96Q!w^&!wy,!#3I$SO2S@T!#X6I@!v@'M!#X6jM!st%!uK+M!$r_2;O4Q@T!#X@%@6!yF,N!#X3%U!xN&V!#X3%!sI0!#X3/WQ9MQ@6Q@V!sL2!#X3$X!#X3+6Q@6!#X3&6O!#X3'6Q@6!#X3FUQ@X!v:fN!tl%!v:+N!#X3=?O4Q@W!#X35>JQ>K!#WZ3Q!#WZ/QO!#WZ,@7!#WRC!$kN%1!#WR&XO2Q44Q>Z!s^1A!#UU+!#W@&?oQ!#W@'@8O2Q?p!#W50!#UZ'!#W5,@:!#>,$@:!#W53!#UL%!$oK8X!#V4%Y!#Up%!&[E%@Z!#WM3!sI&!$A<5Y!sj&!%jU%@!$k_1Q!s?&!#WZ5Z!s`&]!sG%@!$kc1Q!s?&S@^eQ@^Q?GQ?IQ?JQ?LQ?MQ?NQ?OQ?PQ?QQ?SQ!$:j$!#U$$!$;%%@_!#U'/eQ!#U''@=O2Q?t!$>H,@`!#T|%!#S\&a!#U#/@>!w#&>!#U#/S@b!#U&%!#SB&c!#t^5!'[A$S@d!v|&d!$>H0@e!#U=%!sN'f!#U@2!'2v$!$>H-@g!#U@%!sA%S@h!#UC2i!s?$!s0$!s\,i!#UC+!sF%S@jeS@kQ@j!%g|&!#tpV!&f1-!&7E[4mg02ZoS@lQ!&9T+\O2S@mQ1=O3!&7`$!sD%@mQ1:O3S@n!#KYJ!%m6BQ!%m1\!$lC'!sSA!$mE$!$?U'4rO3!#N\+!tcn!t0,o!vQ%!tnP!vp+O7Q!%nt94O6S@o!#M`+!#MVK!%nx'FQ;W!#9T$f1Q!%JE$!#aj%1Zf!#A/0ZQ1Lf3!#<x%!'`U%1LQ@!'%,%@qQ1Lf4!&,_84!#Af%!s]&@q!#;-%f5!#LS;!#L50df0Q<Np+01kp+01lp!#K_&Yp+01Z!%Yf%!%oP6k!u$&r!u$,!&tV$S@!$=w&j!#Cn;j!u-&!sc&@s!#Cn0!%oM~!%oM~!%oM2@KO2S@t!v>'K!%dM$@uQ@H!v41@I!sR&v!s4$u!v,2!#LR-2aQ!sx%@O!sm1@vQ@!%oM,Q<mQ@J!#GI%!%oH&!#Ia%Q80f@Q2cQ@K!#J}%!%oE$<uQ!%nP$!#6e$@SQ@SO3S@w!s:,!#Dg'IO2S@xQ@xO3S@y!%ny$@zO2S@{!%ny$<xQ:AQ!s4$!s/$wQ@z!%3$%@S!%nc$!s^$!s:'xO2!%n>%!%n;%Q<y!t:%!#L:0p!$[Z$!#G0%!%k|8@SQ@xO!%n8,Q<zQ<|!s/'{Q>qQ!$tJ4O4!%mQ/@|O3S@}eQ@}Q!%mL3!th&!v+&!%mR:p+01N!#KL$!s3+!%mX/@~p+022fB!sF+==O2SA0!#N:%NQ>sQ@|f7f0!#P/$<!x5$!s\%Q80fBQ2cQA0!x5,!%le&23fC!%Es+O!%e9&A1Q7;!%mS/23Q80fCQA!si54fD!si,P!si+2!si44Q80fDQ!s@$!si%6Q1JfEp+01RQ<!uT'Q!uT&3!uT&QQ>sf:fF!%m9,fE!uG$3!$Ji,RQ<BO!t0$F!t\,R!t\&!#R{%@Q!%m//fG!sP,S!sP/!%b+,29!%Py<!%Q,1W!%P:1iO2SA4!s;2oO!%b+8!vZ$O2SA5!%Yo&A6!s^-23O2SA7!%PX=!ue$O2SA8!sg+9!%b?8c!sG+:!%T,/25O2SA;!%Qj=p+01g!sd+<!tM3!,s2$A=!s\6e!s\+>!t@/1O2SA?!uLBQO2!sd+@!sy,kO2SAA!t:6a!sT+B!%]O%AC!%bOJh!sb+D!tU3TO2SAEO2SAF!s_6f!s_+GO4SAH!uZ,!v2$I!uZ>Q<i!uX+!sw,lO2SAJ!t86b!t8+K!uS%L!ss0!#aJ-4O!+~q,AM!ur>!u],MO2SA!%bB'AO!%bc8d!sG+P!x>/0O2SAQ!t0BOO2SA!%fX&SA!s|-jO2SA!%Z:'SQ=s!sJ&UO4SAV!%XT'27Q=op+026Q2^f1!,2_V!-by+AWO!%b,2AX!%b,%AXO2O3SAYQ!,2&:!sd$!,2&,!%bH']!s<'5AQ!,2@$!,}B&3SAZO4SA[!,2;/!zb/ALQ!wt2AOQAFQ!w3$AQQ!v%1!xf&!+i+,!%bn+SA\O2SA]!vK5!,1x1AYO2SA^O!%bm0=oO2QA^!%bm2AY!%bm@!uQ$O4O2SA_O!%bm,!s^$A_!,1xVAUQA!,z~%AQQA@!z4/!t7$!,xH3A=!yS&aQ79!vY$O4SAb!s],6!#71'AHQ!}X+A9QAJQ!|j'cO4SAd!#3DA!#83/!{N,UO2SAeO2SAfQA<O4SAgQ!#7i?Q<e!~g6mO2SAhQ!#7S$SAi!~L<5!~L0j!tz9!tr2NO2SAk!}B+lQ6>QA>O4Q!#7<'A6QAAQABO4SAm!z5,8Q!yk%7!%lt/!,2s-cQ7dQAE!+uE+AZO3O3SAnQAEQ:G!t'$n!u>+p!$Sl$ZO2SAoO2SAp!sM8!%{>%AEO2!#V<%QApQ7f!t8$A!t2$Q6]!ss,O6!%6T&!ul&O1QAo!sF%<v!#7~$1O6O6!,4l'!t8+A\!%3t%!s<$!,C_%2RO!&%A-;Q2RO!%jk&A]Q7!uX$qg02[R!sg+!,AH&AqQ2R!,AH12:!w-'!y|-AiQ!x-2AlQAf!w`+!wO%SAr!wR?!#5d3!,Q6-!,g>:!s%2k!#5q2!#3^+s!s95t!#64&t!#5<$ug02\\Q!,Q9+4O1!#68,s!#68,2!%rV$AvQ2IQ56QA!&5[%3SAwO2SAx!,Q65!~&'!wI$SAyQAcO4Q2^QArO4SAz!v9%2\!ze7SA{!#5U0uO2SA|!#5U1A]O2QA|!#5U3u!#5UAx!#5U'}!#5U/uO1QA}O3dg02]H!#5Q8!uL+AqO2!uI0!uF%!z%+5@QAv!s2$w!|f%~!}F9!t5,!v1'!sPBA{O2!#7FTBQAA!#7F%?QA9O4QA!#6#4F!sH%79!{1$O4SB0Q6>!si'!#5u,AaQ!#5J+B1O!%rRBAT!#7%7VO2O2SB2QADO4QA!-2<9!#41-!-{G$SB3!#705nO2!#9>%!#7&;6O!%r[9ASQB2QAGO4!#9a,@!#9a+O4SB!#6Y%9!wg&8Q2^f3!#6Y5AqQ2Rf0O5g02^SQ!wk;B0QAyQ!v['!t++f0!t'>[QA~Q2\g02_\QA\Q2[QAvQAw!#T,%2[O2O5O4!tI$`dQ1J!#y];!/'J%B5!#RP4<e!#yP/B6!tf%2QB5Q!$pu+LQ2!'qC$!-kx&SB7O!$q>-N!sG,!/=y%B8!$px0SB9fhf8f!#8%$FQ3f!',r$b4SB:!u0<U!u0&;!u05B3!u0/QB;f0!#8]%T!$If5V!#oc1VO!$H73X!#je/!#ld&!#q90!#oO&!s^%?oO!$Im0!#nP%!#qAC]!t\2]!#qA%b!s^1A!#n,&!%bF2[!#nd$B<Q!$Ih-B<!tL&Q1b!s3,!#q^-!s;&!%bC8\!s{&=!#oH$B!#mu%B>!#qv3!sI&!#qv8]!sm&!%4S$SB@!u_%B@!#qv3!sI&!#qv5!-kY%B!'`o&!#qs/!s<'!#qs4_!s]&!#tn%B!%4-2!s?&SBCeQBCQ@_Q@`Q@aQ@bQ@cQ@eQ@fQ@gQ@hQ@iQ@kQ@j!#qs%!#nW$!#qp/jQ!$Gu1!+dH%!%^w&!s5%SBD!$H&3!%X%%!%1K4!%WJ$SB!%4_%B!%4_7!%Wo%!#r04!+cG$SB!z]&BF!$HD6!+cl%!#r&1!-f~&!$HA2m!sT2!t7%!'>4$!s0$!$H>4!-gP%BGeQBGp-0!&^iD!#mf9!#n<:c!#n$A!%/g$!&]C+!t-R!t'AtQ!$h8-Q@oO7g02c?!sZ7O5O!'zHC!#nA$i2e4__p!#8D$e!vS-aQ1gf1Q1TQ4|Q4|!yt$!s;$!s9$}Q4{!&^@$Q3~!xX&!&^A'!s+$ef0!yw$`!|-%2!-a|%BH!#4&%LQBH!-b/$BI!yD$!sK$O!$i6&!t9+!#f<'o!sg&J!s\&K!s\$!z,$JQBJ!to1BK!s\+!&18$!tZ&!sN&!u&%!#mO~!#mOiQB:QB6QB5Q3fO3!,-b&B9O1O1g02ccQB7QB8O2O6O:!/,_%2QB5QB9O4!#:%5W!#8K1W!#:%->X!#9w@!$%q&!sT%@9!#9w-@\!#9oC^!tJ2^!tJ0c!sf3A!#9$+!#9w&B=!#9j0=!#9j&B>!#9b1=!#9b4!#8[$YQB@!#9J4?!#9J7!#8;%SB!$8o%BL!#9=4A!#9=4B!$|$7B!$|$;!-}f$SB!%w'%BM!#902!%wi%BNeQBN!#8d%e!#8d4f!#8d2f!#8d&@>!#8W3f!#8W4!$&n$YQ@d!#8J6g!#8J:!$&P%BO!vC&O!#8J6h!#8J7i!#8J9i!sT2B!#;'$!#8@4!#;/&PeQBP!v8&j!v85k!v83!'rE&QB!%#A4k!v85!#:v$YQBF!v87l!v8;!+qV%BQ!v8&Q!v87m!v88n!v8:n!sT2!t7%!&u'$!s0$!vB5!+GM%BReQBR!#;VA!#9xB4q!#9x,!%p}D!tq$!#8z$3!%pE,21!+4O+!xN%I!#8s'2WO2O3!#7@~!#7@j!wG&LQB;!-o~$B!&a?&!#GP&V!$$F$1!-p>%f5!-p;3p!$Gn$!%?fK!/AX&SBS!%?i5!st&!%?l9!sD&!%?o9!sD&!%?rB!sM&!%?uABTO!'AT$Tf>!#=W+V!%G=$!#=T$U!-pY+f4QBU!t66J!v7NS!%Bw<!sq&!v4>J!v4@J!v4IJ!/;WF2e=!xw$p!#<y$!sk$!%pC-XO!%pC=!wB%!,h85A!$~0-!v@'vQBS!%p4:!sp&!%p74Ae!yk;!%p09!sD&!%p39!sD&!%p6>!sI&!%p9>!sI&!%p<HRO2SBV!%m10A!1j-8BV!%p2?!tE&!,:a4A5!sR0!u_-!,h94A!%&'-QAk!t4;!%pJKT!%pJ$BWO2SBX!%oi6BW!%pJ9BX!%pJ@?A!%pB5!tn&!%pE9!sD&H!#3x?!%pKkBY!s{,!#[Q&Z!s9,!#[C&[QBTQ3`f@f2f0Q!/m:&!#Ga&YO!/m0'O<!#7?&p+01Wg02fSQ1|QBY!u{-LQBZ!~v0NQB[O2QBT!tf&4fwf6fIf7f?fHf0f:f9O8i2f2D!$7]$fi2g4R30!#9j$g!#9j$i2h5R30M!#;N$hOBi2i3sf!#:H$iOBi2j4Heqm!s6$j!s+$0i2k2ST!s2$ki2l2W!#:F$li2m5R30!s5&mi2n2MU!s2$ni2o3dW!#;L$oi2p!tB$!sB%pi2q3GO!sv%qi2r2Z!tL%ri2s2F!#;+$s!u&%i2t4R30!#;d$ti2u3dS!#<O$ui2v4dHP!#;a$vi2w9diet_hull!s9$wi2x3dHd!s3$xi2y3dH!s@%yi2z3dHa!s3$zi2{2C!vA%{i2|2M!#=3$|i2}2H!#=i$}O!s-%i!s+$ji2~2m!+np$~!s+$k!s+$!t'%!vW%n!s+$o!s+$!/4u$q!s+$!+ow$si302Z!wk$3!sn%!wc%u!s+$v!s+$w!s+$x!s+$y!s+$!#A$${!s+$|!s+$!tf+!s-C!s+$!th%!t\%!x{&pB012gi314R30MpB0131!,:}$n211100001012!s/$0!$Tb$!sZ%t!sL?212!&3^$!v0%ni323LO!s?$32i331K!t8$!#c=$f!s2$!t&%r!s+$qi342SI!s>$4i353PV!s3%5i362SS!s2$6i373PV!s3%7i382P!s2%8i392S8!s2$9i3:2SH!s2$:i3;2S!t6$3;i3<3PV!sK%<i3=3PV!sL%=i3>3PV!sM%>!t]$si3?4LOSP!s:$?!s:$k!s+$|i3@4body!s@$@i3A3fs!s{%Ai3B1B!s1$Bi3C1!t+%Ci3D1!sn%Di3E1W!s1$Ei3F3st!tB%Fi3G3wb9!s3$Gi3H1w!s1$Hi3I2ml!s2$Ii3J2w!vK$3Ji3K2lv!s2$Ki3L1!u|%Li3M2p!s=%Mi3N2lo!s2$Ni3O3fs7!s3$Oi3P3fs6!s3$Pi3Q3fs5!s3$Qi3R3fs4!s3$Ri3S3fs!wu$3Si3T3fs2!s3$Ti3U3fs1!s3$Ui3V3fs!u=%Vi3W3fra!s3$Wi3X2t!t5%Xi3Y2t!t4%Yi3Z2t!t3%Zi3[2t!t2%[i3\3s1!s}%\i3]3s1!s}%]i3^2s!v;%^i3_2!w5&_i3`2a!uL%`i3a2a!t<%ai3b2a!t<%bi3c2a!t<%ci3d2a!t<%di3e2a!uG%ei3f2a!tG%fi3g2a!tF%gi3h2t!sJ%hi3i2t!sJ%ii3j2!x$&ji3k2tp!s2$ki3l2g!s2%li3m2s!s2%mi3n2!v4&ni3o2fc!s2$oi3p1F!s1$!sO$2\i3q1Q!s7$qo").
Qed.

Lemma init2_seg5_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H B : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m S (di_s4 body pv wr wb9 ml W P H) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 -> 0 <= W < 2^64 -> 0 <= P < 2^64 -> 0 <= H < 2^64 -> 0 <= B -> B + 2^20 <= 2^64 ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> (S + 5968 <= AddrP.img_lo \/ AddrP.img_hi <= S) ->
  ro_cells psegs m AddrP.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrP.d_z_errmsg)] ->
  ro_cells psegs m (addr! (AddrP.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)] ->
  (* a NULL among the four: the failure tail at deflateEnd's entry *)
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (ZdInitRawHzP.zs_fail_hz za zf j0 j1 S) -> rw_cells psegs m1 S (di_s5 body pv 666 wr wb9 ml W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegs m m1 ->
     (W = 0 \/ P = 0 \/ H = 0 \/ B = 0) ->
     forall a2' a3' : word,
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x304))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)
                a2' a3' a4 a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_deflateEnd) fc None m1 (seg_rom psegs))) ->
  (* all four granted: the frame released, at deflateReset's entry with a0 = strm *)
  (forall (m1 : mem) (a1' a2' a3' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp) ->
     rw_cells psegs m1 pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m1 S (di_ok body pv wr wb9 ml lv st0 W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegs m m1 ->
     W <> 0 -> P <> 0 -> H <> 0 -> B <> 0 ->
     evt psegs Q
       (MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 pv) a1' a2' a3' a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
                fs8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_deflateReset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 B)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x25c))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR WR PR HR B0 BH PVI SI GOT ZE KF KO.
  unfold ZdInitRawHzP.zs_st_hz in ZS. unfold di_s4, di_x in DS. pose proof FR as FR0. unfold di_frame in FR. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the six steps below store into the state *)
  (* lwu a1 = lit_bufsize ; ld a2 = window ; slli a3 ; sd a0,16(s1) ; sd a3,24(s1) ; beqz a2 *)
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (pbs_val ml), (zx32_lbs ml) in * by lia.
  pose proof (lbs_range ml MLR) as LBR.
  (* the failure tail from any of the four tests, with the memory at the test *)
  assert (FAIL : forall (m0 : mem) (a0 a1 a2 a3 : word), W = 0 \/ P = 0 \/ H = 0 \/ B = 0 ->
            mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -80) ->
            rw_cells psegs m0 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
            rw_cells psegs m0 pv (ZdInitRawHzP.zs_st_hz za zf j0 j1 S) -> rw_cells psegs m0 S (di_s5 body pv 42 wr wb9 ml W P H B) ->
            ro_cells psegs m0 AddrP.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrP.d_z_errmsg)] ->
            ro_cells psegs m0 (addr! (AddrP.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)] ->
            munch [(S, S + 5968); (pv + 48, pv + 56)] m m0 -> wmono psegs m m0 ->
            evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0
                     a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr)
                     (Z_to_bv 64 w) (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x2e4))) fc None m0 (seg_rom psegs))).
  { intros mq a0 a1q a2q a3q NUL MIq STq FRq ZSq DSq GOTq ZEq MUq WMq.
    eapply (init2_fail_hz Q mq F fc ra sp gp tp t0 t1 t2 a0 a1q a2q a3q a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6
              fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 lo pv S lv wr ml w wb9 st0 W P H B fs8 body); try assumption.
    intros mr MIr STr FRr ZSr DSr MUr WMr.
    exact (KF mr MIr STr FRr ZSr DSr (munch_trans _ _ _ _ MUq MUr) (wmono_trans _ _ _ _ WMq WMr) NUL a2q a3q). }
  destruct (Z.eq_dec W 0) as [W0|W0].
  { bto BW. apply FAIL; [left; exact W0| assumption ..]. }
  bfo BW.
  (* ld a2 = prev ; beqz *)
  zstep. zstep.
  destruct (Z.eq_dec P 0) as [P0|P0].
  { bto BP. apply FAIL; [right; left; exact P0| assumption ..]. }
  bfo BP.
  (* ld a2 = head ; beqz *)
  zstep. zstep.
  destruct (Z.eq_dec H 0) as [H0|H0].
  { bto BH'. apply FAIL; [right; right; left; exact H0| assumption ..]. }
  bfo BH'.
  (* beqz a0 (pending_buf) *)
  zstep.
  destruct (Z.eq_dec B 0) as [B00|B00].
  { bto BB. apply FAIL; [right; right; right; exact B00| assumption ..]. }
  bfo BB.
  (* sym_buf, level, strategy, sym_end, method ; mv a0,s0 ; the ten loads (1.4: s8 too) ; addi sp ; j deflateReset.
     zlib 1.4 (                 ): STATEMENT CHANGES as DP/Zd/ZdInitRaw2P's: [di_frame fs8 ..], fs8 in the
     deflateReset row, the z_errmsg GOT slot AddrP.a_deflateInit2__1 *)
  r30_cut DS.   (*      the 23 steps below store into the state *)
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. zstep.
  r30_join DS.
  rewrite symend_val in *.
  release_frame FR ST (bv_unsigned sp).
  eapply KO; try eassumption.
Qed.

End Hz.
