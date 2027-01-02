(*         (Part D, ZD_P_SMALLS,           ): deflateInit2_ LAYER A on the plain image, part 2: segments 2 .. 6 and
   the failure tail (the lemmas of ZdInitRawP's text after segment 1, split off for build time;
                                     ). NEW.
   zlib 1.4 (                 ; read in the 1.4 plain ELF at crc32_z+0x4b8 .. crc32_z+0x5ec): STATEMENT CHANGES on code facts:
   the frame holds s8 ([di_frame fs8 ..], ZdInitRawP), restored on both exits (segment 5's deflateReset row and
   segment 6's return row name fs8; ten loads); the GOT slot of z_errmsg is AddrP.a_deflateInit2__1; s6 is w_bits
   from segment 1 on (the lemmas' [w] is whatever s6 holds: callers pass wb9). The walks are 1.3.1's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitRawU.   (* image-free lemmas, imported by name *)
Import ZdInitRawU(swrap_id32, negw_small, di_ok_facts, sllw_1, sllw_128, hshift_val, sllw_64,
  sx32_small, shl1_range, zx32_lbs, pbs_val, lbs_range, symend_val).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRaw2P () := KReplay.lz_vm "#$T>I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!uj:5!uZ$7Prelude5bvmap!tAG1I!uQ=Z00!t_<4list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib3Mem7mem_invC:!siT4D17b2DP5DPImg5psegs!tXZ5Frame3stkC56Stdlib6ZArith6BinInt1Z3addC!y:@;bv_unsigned!yA>Z03!t3<2le!s`@2!uVZ4Step8rw_cellsC;!w2\2Zd:ZdInitRawP8di_frame!uG>t!uG@1!w6=pow!z625Logic2eq00!s]<6modulo!s`9or!zj\!v`&o!v`%K!{wA2I!zEZCells4cell00K!sje1!zoA7Z_to_bv!uDB1!yFl5zs_st!sumdi_s5!sul7zs_fail!#3J_5munch!#6/<prod!#9@-!sF81!tQawmono!{N[Exec3evt!sfZ6MState2MS!#71`mkRK!#;MB!#5dZ8PropExec7seg_romC!#3465proj1!#3O73and00!s\83notC!#?xX5wview!#<:]2wa!#609x!#=:_3mrd!wSD!zra:!|E$_ref!}5a:!{b$!sn%!~v`;!~v+2P8r30_cut3!#79e2!sjf5!wS<3nat!#E;-!sE71!v7hCellP2sl!#=V<mu!sC=6shift!sc>div!|m23Nat;of_num_uint!u[26!#?B$4uint01!sC27Decimal!sD%7!sD@:!sD@!t$A;!sD@2!sD@6!sD@8K!~79q!#Ax=6of_na!#7oZ!z/%:cells_siz!#Cj<>pow_pos_nonneg!#4174True!#C==:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!tT;7div_mod!sG<=mod!ua$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v{=!#7#Z9LiaTuning9zify_doneI!vq5:ZM!s1';!ue%!t1$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Bt<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#4e3!uq31!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!#G'>!sF$1!t@A=!t@0C!y}<4find!#C178eq_ind_r!#Ducv_auipc!#N+@9bv_!#Us&!#\YB!#NwAD!#Nw%_obligation_1!#R7^F!#W^&_!t$'add_r!tTA6!sM%!#\zH4sext!v?Econc!#:Q[!wW,b!wW&!snZ!v1$ast;sf_evt_stepK!u]@5Instr5inst!}n$!v1Htree!sSQ1!#JyY:fetch_wo!#I?=!}+%2!t0Z8is_ecallI!vFM!#cMBDecodeC:d!s-$_any!x?c8sf_congTK!u\Y>!#g[&result!#<b[!zh+6!|Q$i!w;Z=ov_read_bytes!|lA:bv_extrac!#_x>N!yyM6BvBase@le!tM%_to!yw$!#EF_6c!uA%!#Qc]le8!se^8load_u64!#6M^@!#a^&!wd%!#HRa7cell_at!#<>;3na!#kK\!t2%5csize!uj_D!#996!|,c9b_addsext!~Xc<sf_!xI$goal!#7rM6!sRHmsize04!tsc?sf_install!t{$!#6J@3Sem4core00K!sOJ1!#=CH9bvmap_se!w=d7sf!#Z'$!toD2w!{$[!#bQ%6w0_lit!t8E5alu64!xFHaluop!#84d8alu_addi!z7N8!#<wZstore_ok!sfZ<write_to_mem!#8ZQ=!~Y$!#8_&!wPFlow32!#8;`4!#IR76!#IR$!#5#_!#v,&_!vp'!#7o\!sw$>!sn%!#;s$4'!|ic=sf!th&!#5%Q7!#5%M3!ttc@!#5%,!t|$!v``!wY+!#YO$!xL_!$#^%!va&!#?]_!sw$A!yE4!u`i!}E$!sqZ!#=r$8cell_up!vN[3TacA!uK%lb_of!wC&!#?t:6length!t;eu!t;-!ss]5dfact!#Uv5;ZifyClasses7rew_iff!sMB5mkrel!#VK8if!#;0&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#c|14Znat5Nat2Z9i!#g'&!#`gE8!sJF6!#]uH3!#99]:!zm%_le4!y|^?!#3M%tx_introK!sq]4ib!#bK$!y|63and01!#]d;trans!sD87f_equal!#;s;sym!#iE;9add_assoc!}>_ib!#5j\3Tac9!w%+!sk^@!#6V'frame_h!v/,5Lists7ListDef6firstn!sE<repeat!#ir?3!sD@!#f86!#k&:2!{mD5Psatz!|>F!sO&2!tLN!#h2I5!w]^B!#S7'!w]%lit!st^=!$#3$!#FG$h!#t>75False!#n?G5!sJF!#4/Z!$$C$6insid!#v_<7add_0!#hv[3Tac6wds_okI!}v^wdesc!$9M[!si-1!u>^>!xI/wd!w=`;!$+Z$!#B?^3Tac;stk!z&'!#9~g8!#rUD7!t7Z!#S1%;lit_add_lit!#JWM!#J'c:sf!#:B$MR!sqc!#fH&1!soc7sf_btgt!ya`B!#9M'!uU$por!sva=disjoint_from!#4/E1!$4\l=r30_run!$'|%!s~l9r30_join3!#JY;3app".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import ZdInitRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.   (* rw_cells_app, for the     cut *)

(*     (                       , FOR G08; PROOF-ONLY, no statement changed;         's DU method mirrored, its block
                                           word for word): the stepper sizes a store's target cell list, and every list it
   transports, by `cbn [cells_size csize Nat.add]` in unary nat. The state's list (di_x) holds two big runs (CB 2804 at S + 204,
   CB 2880 at S + 3008: 5684 bytes; the DP layout is the DU one, ZdInitRawP.v:299), so every store into it cost seconds.
   Around a walk that stores, [r30_cut DS] cuts DS at the runs: the cells before them at S, the runs at S + 204 hidden from
   the stepper as [id], the cells after them at S + 5888, with a write set that leaves out the runs only; [r30_join DS]
   carries the runs over the walk's memory in one transport and joins the three parts back into DS, a plain list again. *)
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

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** Segments 2 - 4: the window / prev / head zallocs returned (W, P, H: NULL or the grant + 32); each stores its
    pointer and calls the next zalloc; segment 4 also stores lit_bufsize = 1 << (memLevel + 6) and high_water = 0 *)


Lemma init2_seg2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s1 body pv wr wb9 ml) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_s2 body pv wr wb9 ml W) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 AddrP.f_fa_zalloc_hook) a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x218))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 W)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x200))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_st in ZS, K. unfold di_s1, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* ld a4 = zalloc ; ld a3 = opaque ; lw a1 = w_size ; sd a0,96(s1) ; li a2,2 ; mv a0,a3 *)
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sx32_small (Z.shiftl 1 wb9)) by (apply shl1_range; lia).
  apply K; assumption.
Qed.

Lemma init2_seg3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s2 body pv wr wb9 ml W) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_s3 body pv wr wb9 ml W P) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 (ml + 7))) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 AddrP.f_fa_zalloc_hook) a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x234))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 P)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x21c))) fc None m (seg_rom psegs)).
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

Lemma init2_seg4 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s3 body pv wr wb9 ml W P) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_s4 body pv wr wb9 ml W P H) ->
     munch [(S, S + 5968)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 (ml + 6))) (Z_to_bv 64 4) (Z_to_bv 64 AddrP.f_fa_zalloc_hook) a4 a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x258))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 H)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x238))) fc None m (seg_rom psegs)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_st in ZS, K. unfold di_s3, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  r30_cut DS.   (*      the walk below stores into the state *)
  (* sd a0,120(s1) ; li a1,64 ; ld a3 = zalloc ; ld a0 = opaque ; sllw a1,a1,s7 ; sw a1,8(s4) ; sd zero,64(s4) (1.4: high_water at 5952) ; li a2,4 *)
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sllw_64 ml) in * by lia.
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Segment 5: the pending_buf zalloc returned (B). pending_buf / pending_buf_size stored; any NULL among window,
    prev, head, pending_buf -> the failure tail (status = FINISH_STATE, strm->msg = ERR_MSG(Z_MEM_ERROR), deflateEnd);
    else sym_buf, level, strategy, sym_end, method, the frame released, and the tail jump to deflateReset(strm) *)




(** the failure tail (+ 0x2d0) on to `jal deflateEnd` (+ 0x2ec) *)
Lemma init2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H B : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> (S + 5968 <= AddrP.img_lo \/ AddrP.img_hi <= S) ->
  ro_cells psegs m AddrP.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrP.d_z_errmsg)] ->
  ro_cells psegs m (addr! (AddrP.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)] ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s5 body pv 42 wr wb9 ml W P H B) ->
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_fail S) -> rw_cells psegs m1 S (di_s5 body pv 666 wr wb9 ml W P H B) ->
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
  ltac2:(KReplay.run1z (kr_t_ZdInitRaw2P ()) [] "#2WVp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q!sP%=O1S1>O1S1?!tH%S1@g003dQ!tC$4PS1A!t:$!t2&BO1S1CQ1;O2!sn'!t6$DO1S1EQ1;!s%~!u9$55S1FQ!s%H!sU$SS1GQ!uX%Hg0063S1Ig0076S1JfaO2g008=S1KQ1Jfbf?g009>S1Lg009[S1MQ1:f^!sL$:ES1N!wF1!v'$OO1S1PO1S1QO1S1RO1S1SO2O4g00:cS1TQ1Lf@g00;?S1UQ!sG%VO2Q!t'%_O2!t,$;]S1WQ1JfdQ1L!sB&`O2Q1S!sE$<bS1Xf4fJfIfHfGfFfEfDfCfBO:!t8$>4S1Yg00>PS1ZfAO2Q!tG%Bg00>nS1[Q1U!x6/\!s6$!xq$]O2S1^O2Q1[Q!s>&!yL$_O2S1`!tL$?KS1aQ1Fg00?eS1bfCQ1]O2Q1ZO3Q1YQ1ZfC!tA+D!so-!yR%A!tE+cO1S1dO1S1eO2S1fO2Q1!u\$a!wx$bfE!t#,g00@ES1g!s}&G!u8'!s%+A!t$/hO1S1i!s2%jO1S1kO1S1lO2fF!th+F!si7!s+/A!xB&m!sn%nO1!s$1S1oO2fGO2O2Q!tg+HQ!t5$I!t5&!x$$hO2fH!sM4oO2fJ!sM/i!sM5J!st$!tw4!s%5!wj$p!tp3!tt%q!t3&!skD!s%%!uv+d!su7!t%1rfJO2S1s!u&2oO2Q!tE%s!yH$@_S1tQ1Jfp!tT1A!s%'!tE+!tW5!y;$uO1S1v!tB%w!tK'xO1S1y!tc5zg00AdS1{g00BDS1|g00CHS1}g00DLS1~Q1:!tV4!tG/x!sn$20!t#221O2S22O1S23g00E2S24Q1|O1O3S25O4Q!uZ%q!uZ9!su56Q1{Q1|Q1}Q!tb63!tn7!ss%7!sp1!s|17O2S28O1S29Q!tn-:O4Q!#3Y$rfNg00ERfMO1!s;+s!s;$FaS2;fBfO!tY'AQ1OO1S2<O1S2=O1S2>fLfIfK!#3{&O!s~$@Q1IQ1Jf0O2Q!#6;$1fS!#4h+rO!#4h$S2?!t?+2!sE,s!sE&Q1XfGf]f\f[fZfYfXfWfVfUO!u1,3fTg00H0fS!u1-4fTQ2;fHfU!u+-!vJ+PO1S2@!v=,AO1S2BfRfOfQfMfLfKfJ!#64%IAS2CQ!yM$JDS2D!#90$O2S2Eg00JdS2!#9C%fUQ1LfU!{N$O4Q1{Q2EQ!sC'Q1LfV!x9-u!tF%GO1S2HO2!sE,jO1S2I!sh$24Q2EO1S2JO3O3fzf5O3g00KDS2!vl${f6!s7$LGS2LQ1Jf}g00MGS2Mg00NHS2N!yX:!|l2!s5/i!yM1!xU$!vK$Q!yh02S2R!t''!ww'x!ww&O2fwfvfuftfs!sJ%fXO2S2S!s3&WO2S2TQ2SQ28fpfofnfmflfk!sE&QO2S2U!s3&VO2S2V!t8+fW!{t=!#7/42W!#65$!sp$UO2S2X!s3&!z4$Y!s3&TO2S2ZfjfifhfgfffefdfcOOf{!v]4!}$12O!tA5[O2S2\fzg00OIS2]Q1;O1S2^f7g00OkS2_Q1JO1O7O3!#B&$!s+Gi202m1pB1120g00Q3Q1TQ1ZfRO2S2`g00QNS2a!#6g$!wS&q!|L+`O2Q1FQ!sF$fS!}C%Yf0Q2?!v<$2ag00QiS2bQ1aQ1?g00RBQ1Jfwg00S?S2cf1O1O3Q2]Q1>O1O3O1g00T=Q1>!s%$!s[&T!}+$xQ2cf2O1!zV$UVS2dQ1>f0O2O3i211bpB0121O2O2!uP'21a!uO$2O2fBO3Q!uF$V8S2e!|P2fQQ1LfQ!|m=RQ!|X'RQ!|P'!|H$S2ffvO2Q2CQ2ffvfv!tl$W@S2g!u_$O2Q!|_%wfw!sA$XH!uB$fS!#71+2ZO1!s4%g00Y[S2h!y3&2>O2O1S2i!sD+Z_S2jg00[cS2kQ!s%'g00\BS2l!y=%!#>{$2ng00\aS2ofGQ!sR-!s%1nO1S2pO1S2qO1S2rO1S2sO1S2t!z3'uQ2nO3O2!#901fIO2!u+'!s;+g00]nS2vg00^KS2w!{D$4O1Q1LfP!s3$cO1S2xO2O2S2y!s8$5O1S2zO2!su-2j!ts1u!{i,{Q!uFA!s%;{!|\5|!s95}Q2{!ub-2hQ2UO1S2~!tg-n!tPZ!s%/}!tI3!tQ+3!#=I'S3!s<-2!wK12jQ2s!tV532!sX,3Q2s!sXE!sd03!t\54!sl5kQ2lO1!sqB4!sq55!sa'!sv2r!sq+35O1S36Q2r!wJ1!{r&!yd+fNO2S37!yG/!sK&!s@%8!s>4Q1LQ37Q1N!#H|$!z&3!xAc36!uc39!uv3!sA,:!|^:L!~I$3;!wwM!tQ0:!t@=<!x31!t@+K!t@%=!s>3J!s>%>!{[r!s%-3<!tt5?O1!s$AS3@!{l2!y15!#3o+hO1S3AO2S3BO2S3C!yD6Q3B!s<71LQ3C!yB9h!#5='^kS3D!t<,AQ15!tr%EO2!s8'!#P#$3F!z-331!vle3@!vKA!s$,S3GQ3!}'3!x>r!s%k3G!uFE!s$aS3H!#6I4!v+63H!sX,I!sX'!#LJ'!s$YS3J!t76I!t7,KQ!v@D!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^3KO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$iS3LO3S3M!$gO~!$gO\!s%~!s%~!s%~!s%~!s%~!s%03L!zTE!s$~!s$>S3N!sKE!s$~!s$~!s$KS3OQ3NO3S3P!$z?3g00_HS3Qg00_gS3Rg00`DS3Sg00`bS3TQ!s%$g00a@S3U!s|1V!%#G1!$wy'y!$}:83QQ3RQ!t&$a^S3Wg00b<S3XQ3XQ!t&3Y!$rH;!sl'Q3WQ3Xg00bZ!sd4Z!sd430!sd7!uT$!sb2[Q30!$|`5Q1ZO2S3\O1S3]!ve4!s~/g00c8!uJ7^!vN'!$t:7S3_!%8_0v!s`,`g00cVS3aQ1FQ3`O2S3!%6T$Fg00d0S3cg00dPS3dQ3JO1O1Q3`O3df4O:Q2a!%@G%xfSQ3JO4!s8-Q1LfS!sw&e!vK-LQ3M!v\0NQ3P!u/24!sk-Q3e!%:k3A!%:t,3Q!%LD$!s$3S3fO2Q3_O4!%9%%!sz&yfT!wE,2X!yc,i!x~3HQ!%4S2!%%2'!x$+2v!%#L1QQ!%45%3gQ!%4,5{!t#&!%2p4!%&B$RO2S3h!{H5HQ!%1b;HQ!%1K;HQ!%0x@HQ!%0M@HQ!%0EFOO2S3i!%0E6!s@$j!%&%8i!%0E@HQ!%/8;M!%,^$k!ud6!%-Q1!%/\'!%-K'!t-/!%+eHQQ!%+]$lO2S3m!%+]7l!%+]:m!%+]?Q!%+X$QQ3EO2Q!%+>:HQ!%'/;HQ!%$D;HQ!%$,k!~4/yQ1LfT!~4&n!ty-L!tC&KQ3L!#5t1N!sA&!#8w$!~H:y!vN$nQ!}k$!xF5!#8]:3g!yR:Y!v6=!#7g:HQ!#7F2!#734HQ!#6hAO4O2Q!%LG${Q2MQ2Nfw!y#,!%Fe$vO!%K:'uftfsfrfqQ2VQ2X!%Jx-fjfiQ3jQ2Z!sf+fUQ!%J=%2YQ2UQ3h!%Is-fbfaOOfy!sU'!%[X62P!#5q$oO1S3!%YZ'S3qO2S3rfxQ2^fzQ!%If,f0!wg&{fV!v'&1}Q2T!#65=J!#654;!sa,!#659S!#65%!#62;J!#626!%F_+!tM/!#6$;J!#6$<J!#6$AJ!#6$AJ!#6$GQO2S3s!uU/~!sT31LQ3s!#5q@J!#5q6!#6e-!uK-!%=:4!%@U,!#6A/!t%'!#5lHS!#5l%tO2S3u!#537t!#5l:u!#5lFS!#5l@J!#5l<J!#5l<J!#5lx|!%U<$!#5l$v!ty-LQ2ofK!#5l<K!#5lA|!vN$v!#5l7K!#5l<!wq1T!|i&!ya7K!#6$<K!#6$<K!#6$EK!#6$H!va'}Q1LfX!va&w!va3L!va=L!vaB}!va$w!va8L!vaKU!va>L!va=L!va=L!vaFL!vaE!#9a$p+01@!#9d%{!#9d2zO!#9d'yfx!%]|$!sJ%fZO2S3x!s3&YO2!#:'&!#9}&Q2YQ!%^@&Q1LfY!#9u'TQ2XQ2V!#:F&!#9}&OOf}Q3rf|Q2^f~!#9>6!ty%1LfZ!xZ$!xW3N!xW=N!xWAp+01A!ul$Lf[!t&%!xa7O!xaKX!xa>O!xa=O!xa=O!xaFO!xaEg00eXS3yQ1\Q1eO2S3z!%tX$Q1\O2S3{!%_N$!sB$!s?'f!%]Q&!%{Q%3|!sK'!sY$}g00f@S3~g00f\S40!t&%f1O3pB0000i232HapB0123S41Q3}Q3~!si'!t'/!sF$2g00g@S43f^!%uK%TQ1Zf^!s0'!s;$S44!s4'bf`!s9$!ts1Q!uY&!sR$5Q3{Q44!uF'^!uF246!ta&!u1&]!u1,!u''7!u'1^!u'38g00h1S49Q1Lf^Q3EO2S4:Q3!%vc&ZQ4:!s1+3FO2S4;!s4'DQ1Lf`!#:O-!u?7_O2S4<Q!wg,_!wg,`!uG3=!uG1_!uG5>!uG1`!uG3?Q43fe!wG/eO2S4@Q!w?/g!w?6g00hbS4AQ1Lfb!v#&B!v#%!%eF%FQ3FQ1ZO3S4CO1S4D!%{,&Lfc!sW&EQ1LQ2vQ3FQ3DQ4E!vQ&!vl$b!s6'O2!%gw&g00iCS4G!s@'!v6&!s[%H!%g-$!u%%Q1Lfd!t3&I!sG&J!sW%4J!wD0g00ijS4KQ!sN&Q1Y!u-&2S4L!sz$!s7%!sz$e!sz&M!sz&N!vU%4N!sW$!sz-jQS4OQ!sN&Q4C!v0'!xs$f!sl&P!t@&Z!uW-k7S4QQ!sA'!s_+!tM%g!s_&R!sD&R!s_/]S4Sg00l9S4TQ!sI&S4UeQ4UQ4Afl!xS%!wc+1]!wc&VO1S4W!s<%fm!wX&1]Q3Dfm!xg&Q1b!s2+!tA'Q4G!s:&!z]'!}:$X!wM/fn!s<&Y!wB&Y!y`0Q4K!sH&!si$]!w<&Z!w<&1]Q1bfo!si&[!w1&[!w10Q4O!sH&Q4V!w'+fp!s|&!vx+Q4Q!s;'!sN+1bfq!s9$fq!sM,SQ4T!s=&S4\eQ4\Q4A!s7&Q!vE+r!vE0r!vE-r!vE6!s:%Q!v:2s!t3&!uu&4]!v:4!sH%Q!v/2t!s^&!#6$%4^!v/4t!v/5u!v/7u!v/5v!t'&_fv!v22!s@'`eQ4`Q1FQ24g00mDS4aO1Q1GQ4aO1g00n0S4bQ1Ff1O2S4cg00nNS4dQ1F!sE%lS4eg00oPS4f!s;&10;S4gg010ZS4hQ4hg011:S4ig011ZS4jQ1Fg012ES4k!s1&hS4l!u%$4O2S4mg013KS4n!tf$WO2S4oO3S4pg013nS4qQ!s_$!s+'mQ!sP%3`O2S4rO3S4s!s9'fO2O3S4tO4g014US4uO7g0155Q!t}&Q4iO2S4vg015Wf0f2Q3ag016IS4wg016iS4xO2S4yQ1aQ!s9$7If0f2O2Q4xO3dg0185!u1$Zf1O3O4S4zi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!sr$!#6X&0!uu&{!#@s%0!u[&|!uP$S4}!xD$127f0fxO1i287__arith!t%$8!sp,w!sp$!sm&w!#Ab+O3ei293H17!sX$9i2:3H16!s3$:i2;3H15!s3$;i2<3H14!s3$<i2=3H13!s3$=i2>3H12!s3$>i2?3H11!s3$?i2@3H10!s3$@i2A2H9!s2$Ai2B2H8!s2$Bi2C2H!tM%Ci2D2H!tL%Di2E2H!tK%Ei2F2H!tJ%Fi2G2H!tI%Gi2H2H!tH%Hi2I2H!tG%Ii2J2H!tF%Ji2K7__sat!tq&Ki2L!s7&!sl%Li2M!s7&!t1%Mi2N!s7&!tN%Ni2O!s7&!tk%Oi2P!s7&!u0%Pi2Q!s7&!uM%Qi2R!s7&!uj%Ri2S!s7%2!tg%S!wd,\!wd/\!wd/g018TS4~!sO%Q1Lf]!#Fg-F!#G/+Df0!#E02R!#FwJ[!#Fw=R!#Fw<R!#Fw<R!#FwER!#FwDi2T1z!|#$Tf!tx$]!{x%50f0O6!us,CQ5!ut4Q!utKZ!ut>Q!ut=Q!ut=Q!utFQ!#OPF!&#B2Q1ZQ!#F&$`!&#C9^!ya&`!&#<+51!y6$O2Q2CQ!s3&!s8%3Q2g!v`&EO!&#C%!s3$!s8%3Q4~Q1;g0192Q3rQ2wg01::S52Q12!&3b$53g01:bS54Q53Q1UQ2<O1S55g01;ES56Q53Q55O2O3S57O!%o5$uO1S58O2S59O2S5:Q1;!{q$;f0!#Q-&!&@$7!#ri1w!#r`6O1O1S5;O2S5<O3!&'L$S5=!u?%!#S,+59Q3qO2O2Q5=Q3aQ1;Q5<O2!sG01MQ1:Q3r!y1%S5>g01<8Q3qQ59O2O6!u&%Q5>Q5<O3e!s5':!s5%g01=KS5?!sj%g01>0S5@Q1DQ1:g01>[Q1D!vQ$2!v/&AQ57Q1~Q5A!#>@$5!x&%Bg01?CQ3rQ57!tD/BQ5<Q1;eO3g01@KS5C!x&&HQ2N!xL$!#Uk1!|5$O!#Un&S5!xq$Bp+01Ap+01@f~f!#p{&bO2S5E!s3&aO2S5Ff|f{fz!#VL3[O2S5G!s3&`O2S5H!#V9+a!#V9%S5I!sH&_O2S5J!s3&]O2S5K!s3&^O2S5L!#W32OOp+01FQ3r!zO$Q2^p+01G!#Vc&Q54!vo$U!y%'!&B%4!s8'2=!y4,M!yG5NQ56!wW$N!zi%Og01AW!t-$C!t-$OO1S5P!sL$!s7$!sk$2O3!w\$S5QQ2zQ2Mg01BCS5R!wh$!s+?g01C0!&61$5SQ2dQ1;fmO2Q5SO4!s5&wO2S5T!s8/}O2S5U!sm'!s]&Q5L!s^&S5V!sQ'!xI$O2S5W!tI1!sZ+H!sZ+X!t'&{O2S5Y!sO2fq!sN+ZO4S5[!t//DO2S5\!uX7!sd'u!sd+]!tG'FO2S5^!sO3s!sO+_!t0/@O2S5`!u9:J!sZ+a!sl&yO2S5b!t&3o!sN+cO4O4O4Q2^!wc=!s\'v!s\+d!t?'EO2S5e!sO3t!sO+fO4S5g!u4,AO2S5h!u4:I!x[1zO2S5i!t&3p!t&+j!u/%!sb%DO2!u1>Q5G!t&0Q5<O2S5k!t'3r!t'+l!tU+~O2S5m!s}:K!sW+n!sU&xO2S5o!t#3n!sN+p!w7%O4!}|%!#8&2AQ!#t=+O2S5q!~C8O7Q3aQ1<Q1EO1S5r!t4$EQ5OO2S5sO2Q1aQ5rg01C]S5tQ1JQ3!uQ$sO3dQ3!#I'%D_S5uO2S5v!#I>'E?S5wQ5OO1Q5u!sR&1<Q2Dg01F?S5x!&F{$5yO1S5zQ2dQ5yQ2FQ!s?$Q!~P$O4O2S5{!tR&zg01FkS5|!s{&{!#J=$G\S5}Q!&ZP%1HeS5~Q10Q2M!zC=!s+%pQ5o!x6%5mQ5a!|#/CO2S60!wn35^!w>%61!wP&|O2S62Q5lO4S63!sg/EO2S64!sa'gQ!zf,XQ5iQ!z-%O4S65!|<B!#4P%S66!y=&!#7u$cO2S67O2S68Q5]O4S69Q!#4;:!#8~'b!#8~%!z}'5YQ5Z!tU%:!sR2!#:q+D!#:q'O2S6!~2?!ti&\O2S6<!zb'6=!vJ&0O2S6>Q5_O4Q!#3z+VQ5bQ5cO4S6?!{1,GQ!zj%F!zj&H!#il,2i2U1tpB012U!#=<$f0O5!#B#'ImS6@Q5<Q52Q5AQ54Q5A!#@}0!#:b'!&KO/S6AO1S6BQ56Q5AQ6BO2O3S6!xw$DO2S6!&bM$!|7%;O1S6F!s1$HQ6Fg01K4S6G!#>_&f0Q2s!x|'g01L9S6H!#?}$LbS6I!s1%M@S6Jf0O1O4S6KO2S6LQ2^i2V1xi2W2bsn10112V00021012W00!w-&2!wQ$M!#B]'6N!#B]3;Q6D!xW$!sB&<Q1HO1S6O!si$Hg01N@S6PQ23O1O2Q6OQ1aQ!uI-f0Q!t]$!tR5S6QQ6MO3i2X1o!tO$X!tL&22!vA&6FQ6>Q!to,Q3!s:%MO2Q!v#$Q!uz$Q6Jg01ODS6RQ2!&@\$4g01PCS6S!s7%6Q!vs+!#A:%Q1zO2S6T!w#$g01QGS6U!sI,zQ25Q2lQ23Q2sQ6TfE!#52&|O!}k%|Q23O2S6V!#3[$!sA&g01RTS6W!se%O2Q6VO3e!#WQ$SYS6XQ2sO2S6Y!uU$XQ2sg01T8S6Z!v`%!sR$!uz$c!|K$zQ3c!$$e$2O1S6[!t;&;Q6TQ6[O3eO<O6!|{2!#GG$!w}%S6\g01U;S6]!x:+6!wi2!v:/6\!z0%!wz:!wR$e!sf?E!sfG!#H;$5<Q5@!|d$:Q6CO3O3S6^g01VLS6_!sD$A!s>%!u#&g01WVS6`!t;,^Q2s!tR$K!y6$WS6aO5S6b!tu0!s5$Q6FeO3Q!#HJ'I!#3>%!#65-6:Q!#4E16=Q5k!#3p'!#3_G!#Fh33!s%4!&X77!s>16A!#3W-c!#3f-!s9%!&cy3S6e!#G@%6e!#3x$fg01XcS6gg01YOS6hQ4x!#GN%!#GF-!sq$!sW$i!sD7c!#Gd%6CO5S6j!#Gd$!v[K6M!v[:!#?G2!#?J$oO1S6k!uJ+2S6l!#7c9S6mQ3aQ!#?J'6fO2S6n!#?J&Q!#?E$5qO2Q6nO3dQ!#?5&Q5wQ6f!#?0-!#>p4!u\$O4O2S6o!#>p&Q5|!s^%6o!#>k$Z;S6pQ1J!tb'!to%!zP%6a!#4q%5~!#@4$[KS6qQ1@O2S6rQ2FQ!s4$g01\4S6sg01\]S6t!w9$;Q6if0!#;c6!s+/cQ5b!#<i%`Q5XO4S6uQ!#IY2SQ5e!#<&%vQ5U!wQ$S6w!#?D-FO2S6x!ww'!#>8,61!#=k-yO4S6z!#?GB!#A:$S6{!#=\/dO2S6|O2S6}Q5dO4S6~Q!#AH4!#?G1c!#?G1!#AR%O4S70!#?G;E!#?G-71!t11n!~$$fO4!#Ax,a!#Ax&S72!#G#%5!x6%!#4O%q!t4&2zO2S73O3!z|%2^!sN%IO4O2pB012VQ!#DZ$6mO2S74f0g01]MS75Q74O1O;!#:w%6@Q22!#?7/2H!#>f%2H!};$76O2S77O2S78Q!#;K'!#6h4I!#>Y&!#6g:!#=w%8O2S79!#=w'7:!#=w221Q77!w/$!sB%!#=o&Q6PQ29O1S7;!#=m-6QQ!su+!#=E'!tx-6>!sF,!#=E&79!#=E3Q6RQ28O1S7<O1O4Q6S!s5$!#=>-!#WE&2!v0$=!ud&U!#Y2+6Q2:Q2lQ29Q2sQ7=!#=979O2S7>!#=9/Q6W!s`%O2Q7>O3eQ!#<|,Q6Z!um&?!#<z226!#<z/7@!#<z'7=Q7@!#<z92!vy$!w$$S7AQ6]!w8+!#<u<HQ7A!xLA79!#<u>HQ78!sfG!{L%22!#<u+76O3S7BO3S7CQ6_!sB$A!s<$!t}+!#<n'HQ7C!#5D$O5S7D!tb0!s5$!#<b2J!#3b&!#3P,70Q!}`56M!}`+!}O%S7E!#90$HQ!#8a$G!#8a%I!#<eJA!#<eG2!&PX,S7F!#<R37!&Px3S7H!#<e%7!}w&IQ6gQ!#<[-1UQ1mO1S7J!#<E+!so$!sU$K!#<c5!tH$2O3Q76O5S7L!#<c/!s+/!#8C-6vQ79Q5_O4O4Q6xQ6y!#Y7$!vY,!#U+4!#<[/7M!vx8O7S7N!#<[/7IO2S7O!#<[16!|^$O!#<[27I!#<[@!uT$O4O2S7P!#<[-!s^$7PO3dQ!#<V3I!z8+!#4&%5~Q!#<F,Q6sQ!#<<'7K!#<<DjQ5i!#<<%hQ61O4S7QQ!#S{+!s+%SQ68!#;#$7RQ5m!z`$!#<9-GO2S7S!wS'!#;&,6v!#:]-T!#]mC!#=p%S7U!#<6/eO2S7VO2S7WQ66O4S7X!#>05!#<61d!#TW2!#>D$O4S7Y!#<6;F!#<6/Z!t11V!}T$]O4Q5WQ5[!sr%[!#<$&I!#3Z%6lQ!#;u&H!#;u'J!#;u37NO2S7\f0Q75Q7\!#;p/g01^US7]!#;u0!#S]&2!#S]$7^O2S7_O!#P?&!#nX,2BO2S7`!#;A+a!t%&3\!sS+Q6@f0Q!sf$!sP,!#;h21Z!sH$O2Q7a!#8_%7`!#n@-!#n=%\O2!sO&S7bQ6]!s_+!#lx&7b!t4$!#n>&6@Q3\!tK,eQ7]g01_:O6g01`?S7cg01`gS7dQ7]!#7I,^O3O3S7eg01aSS7f!sD$A!s>%!t9+eQ7`!#n3$!#6~+K!z-6!{O/7RQ79!{>'7SQ7TO4S7gQ2^Q7[!#3K$IQ!#3+$H!#3+%J!#6~A!#lO613!s%<2!#Le-7h!#6k4i!s95j!#6~&j!y$%kg01b\S7lQ7d!#6Z6i!#l}&!#7C$Z!sA-h!#6u&^O4S7m!#6u/!u~%!s2&YQ!{}5!|\%7`O2S7n!|02!v['!#Le5!un%QO1S7oO1S7!#e>-7q!w28!#e>$!#75+kO2S7r!#7517MO2Q7r!#753k!#75Am!#75's!#75/kO1Q7s!su$!#dR%Q!#dMJZQ5Y!#4,%WQ6v!#:=$!sH0SQ6}!#5K%t!zB$]!#6Z0H!#jf'!#5K-7R!#4~+O4S7u!#6WB!#83%!#6T-fO2S7vO2Q6{O4S7w!#8E5!#6Q1e!#6Q2!#8Y&S7x!#6Q;G!#6Q/y!t11aQ6>Q5dO4Q60Q63!yG,JQ!xp%I!xp&K!#cD-!#c?%!~H$!#c?+Q6@Q6|!#c:0]!#62%1]!|0%zO2S7{O2S7|Q1!#bi'@O1S7}Q4wQ7}g01cHS7~!#3?&f0Q2n!vX&@g01dHS80!s@&g01eLS81Q2n!uf$Dg01fIQ7`!$[H$S82!$%o$]!t1%83n010!s#$201!#Ko%@Q!su&!#H9$feQ3cQ2sO1S84O2O1g01g1!sy$S85O3S86O2S87!#8&'88!#7[1fdQ7{!wj$!sA&HQ85Q1HQ1aQ!u['Q!uV,!xL/!$=c$S89!ui-!tm+89f!$+Z$!u=487O3i2Y1l!ta$YQ4~Q4wQ4xQ4w!tC/f!ug389Q!uI%:!s|;!#Mb+!s]+J!u_/!u#';!so&<!#K^%!sS,!vs%dQ!vk%S8=!sP&>Q8<O3g01h0S8?!sX$6Q1@!t~&!tv$f0O2S8@!u'0L!sw&f!sw+A!sw$O2!#P#'3!sh$87O2Q8:f0O!$6J$J!w9,JQ8;!w#$g01hLS8B!s>'fd!$0M%1}Q7VO!$hW<XQ!',;53x!sX+!$h\<a!$h\BX!$h\65EO1S8C!tU5!$h_;X!$h_<X!$h_AX!$h_AX!$h_G_O2S8D!$e\05JO!$f568D!$hd@X!$hd65KO1S8E!uS6!$hg46<O1S8F!sc-GO1S8G!t76!$hrHa!$hr$8HO2S8I!$h968HO!$hr88I!$hrFa!$hr@X!$hr<X!$hr<X!$hrlS8J!w7$iQ2nQ8;f=!#XM5iO2S8KO2S8LQ!#XP0!sc$O2Q8K!#X6%6XQ2!#do%!s1$Q6ZQ2iO1S8M!#XX+8=!#3c%;Q8!s4$!#XC%82g01i]!#8D$!#XR36|O2!#76%S8NQ6]!#7E&6!#768JQ8N!#6|4!s<$!#9D%!#9<:>O2S8O!#H2%!t#77|!t#77|!t#<!st%!#LD%|!#HU,zO3S8PO3S8QQ6_!sB$A!s<$!uL'g01jhS8R!uK,Q!wp$2O5S8SQ!tu/!s5$Q7}!#H}/L!#@u&!#@f,7xQ!#>|47n!#>|3S8Tp!#?#>!#X}<!#Hn1!#Xt613Q!'K/&S8U!#H`2!s$3S8V!#Hp%8VO2O3S8Wg01l6S8Xg01lb!#HW%3E!#HW+!s{$!#Hr+!#I5'5P!#Hm$zO4S8Y!#Hm%!u`'!#H&2AQ!#Gr/8Z!v#'Q86!#X&,8[!#Gs/8WO2S8\O!#Gs1qO2Q8\!#Gs28W!#Gs@!tr$O4O2S8]O!#Gs,!s^$8]!#m_$mNS8^!#X/1K!z/&7VQ8PO3!yM%!#=3%!#X:4!#Fq;!s+%lQ6!#jd&0Q7R!#OB$!#Fb17W!sH%79!ya$!#HJ-IO2S8_!z>'!#GG,7t!#Fz+!#W{DY!#HJ4gO2S8`O2Q7U!#J27!#HG1f!#HG2`!#JF/!#HD5HO!#HD+!t'1XQ7nQ66O4Q5\Q6w!#HA+!w@+q!#Wg'JQ2^O5f0!#Wd38[O2S8a!#Wd$8aO1O;g01n_S8b!#G_'e!#;7+7v!#@\=Y!#@\3!#;a'!#@W<b!#@WBY!#@W667!#=u4Y!#@T<Y!#@T<Y!#@TAY!#@TAY!#@TG`O2S8c!#@T1H!#=o8c!#@T@Y!#@T7LO1S8d!uS6!#@T1!#@x'!#@U'!t#/!#@DHb!#@D%eO2S8f!#@D7e!#@D:f!#@DC!$l8%!#@=6Y!#@=<Y!#@=<Y!#@=ngf>O5Q2aQ4@Q1T!#ON'3dQ8g!#7L$Q1`O2O2g01ojS8h!#;O'8AQ2h!#Of%ifYQ4Sg021;S8j!sI'ff!x?,8`!|w>Z!|w5!#Ek,!|w:c!|wCZ!|w8|!z@5Z!|w=Z!|w=Z!|wBZ!|wBZ!|wHaO2S8k!|w2F!zJ9k!|wAZ!|w8JO1S8l!uS6!|w3!}C'!#Jz/!t#'!|wIc!|w&mO2S8n!|w8m!|w;n!|wA4F!|o7Z!|o=Z!|o=Z!|ooo!#J-%6ZQ8iO1f?Q!#Im4o!#Im48MO2S8pO:O7!'iU$!#U>'8AQ6P!sr$S8qO3O2g022IS8r!},&Mfg!xM,!v;$fh!v:/!}44[!}45E!sh2!}45d!}4C[!}47!#V;-!tM,!}4<[!}4=[!}4B[!}4B[!}4HbO2S8!%><-!#Vj+!zZ/!%><A[!}/8H!sO0!uK'!}+3!}P'!#;R/!s|'!}+Id!}+&tO2S8!%>778!%>7:8!%>7D!$~%%!}47[!}4=[!}4=[!}4ov!}4&8if@!}/6v!}//8pQ4SO;!$iM$!|}&M!#_=%g!#_=%Q8qO3fgg023TS8w!sh%Q8i!%2E$24ZS8xfhQ3cQ3KO1S8yQ84Q3cg025gS8zQ1>Q8qO2S8{O1S8|f2Q4yO6!$zf&Lfh!t6%2g026GS8}fiQ!sj%8|f3!sR,LQ1Lfi!sR$Q8|O!'kE%3!$o7&j!s@$S8~!so$7TS90!up$FQ8~!sF%!#hE$!#W:$!$i9-26!#op5!#Ps%!'{3491O4O2S92Q1<!'sJ$93Q4~!#WR&X!'},'Q1Lfm!tc%94Q3cf0O1O2Q26O2Q1TQ91Q9!sB$5O2i2Z1npB012Zg028US9!ui-l!sj&7!ul$S98!'n6%!sF,1]!v1/S99g029<S9:!$kj&TQ1Ff!%1I$V!s4%Q1Fg029aQ1Tf1f0O2O1i2[1y!sJ$[!sP%S9;Q98!t4,!si-]O1S9<O2S9=!s>/8|O1S9>!wH$:?S9?!tO'!s%/L!sp0!s19L!sS&!xL$g02:e!u&+;HQ1L!u&&4O2i2\1m!s]$\!v_%S9@Q97Q9=Q!tM_9@flfl!tN%flO2Q84Q9<g02;lS9A!xU$!sx'3cQ3c!sp:6X!z_&!xm'!vx'BQ2sQ1]!z}']O2O<S9COBQ8|Q9>!s>&9!$8?&F!s=%O3eS9DOBQ1`Q1`!sc'!+17,`Q1`!sK$EO<f2O4Q99Q!yb&Z!z,$!}+,!%0I$S9FO2S9GQ!yC=9;!sX$Z!t='ZO2S9HQ94!sl%9<O2!w1cmfm!w1&m!w1'Q9COBO<f4O4Q9GQ96!%-y'fnO2S9I!#I0%nQ8yO2S9J!{b&KO2Q2aQ!sF-!%CG$`O2O2S9Lg02<QS9MQ9IQ9K!sN/!td-3`O1S9NO2S9O!sa$g02=:S9P!s\$IQ3ap-0Q9I!w?$!s1%Q9IO3eO3!vgA9JQ9O!vLcnfn!vL&!v$$QQ8yQ9NQ!zUN9BQ3KQ3`Q3bO<S9R!yh+9EO<O6f8O4Q!vI$=`S9SQ8{O1S9T!yR&!#44$UQ3zQ3|Q41Q42Q43!%3j&!wi%rO2S9V!%=Z+4!%AA1Q45Q46Q47Q48Q!%@[$r!%9Q$9W!%:2%!zq%WO2Q!%@P1t!sO&X!%<5/!s~'<Q4=Q4>Q!%??$y!{K&Y!tf&yO2!%??/{!#tc%!sj/S9ZQ!%?=$v!t8&[!%;4%!%?#,w!sA&\Q!%?#-9\!%;;$9!v$$b!s6'O!%73-!s;'Q!%>o4x!s{&^!sl&!%BX%9_!u`0Q4KQ!sI&Q!%>_4y!sj&`!sj&a!#9d%a!%7K2Q!sI&!%>Z2z!sg&b!sg&c!%7Z0Q!s?&!%>X2{!s]&d!s]&eQ9d!%7g0Q!sB+feQ9fQ4Ap!%L{$!%:w-p+01BQ!%:z,!s7&!%:}&!s5/!vs-!s=,!%;'1p+01!+@{$S9gO2S9h!vp$!%E#0Q4K!sN,!%;41p!$zv$!sg$i!vj&i!vj3!sK,!%;:-p+01!+AF$S9j!vd1!sA,!%;C-p!$nr$!sW$k!s3$!v`1!sF/leQ9l!vb&F!vb5G!vb3G!s^&m!ve+!s8'n!vh4G!vh;H!sY&o!zW&o!ve7H!ve;I!sd&p!ve&p!ve7I!ve8J!sa&q!ve5J!ve8K!sW&r!s3$!ve5!sF'seQ9sQ1FQ24Q!%?--Q4cQ!%>r'2>ES9t!%<n+gQ4h!s%$ig02>iS9u!sB7Q4e!s=9jQ!%>H41oO2S9vO3S9wg02?MS9x!sA'qO2S9yO4Q4uO7!s|B!sX%rO2S9zQ9xQ4m!s^&S9{O7Q2]Q4hO1Q!u$^!u-2!vd$|O3S9}!s9&2zO2S9~O3S:0Q!u<+26O2S:1!u<N91O2S:2Q9xQ9}!s^&O7O8Q4vQ4zpB212!%;B$!%;7$6pB!%?s'!+FW&0!vv%:3Q!+Gy'rf0O2S:4O2!#Hw/1!u@%:5!u5%:6!#Hv-:5!#8r/127f!#M?$fqO!%=7$8!ss/p+01L!sv&7!sv$!ss07O2O2e!s]$!%<U$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Si2]4cstr!s4$]i2^3HB!%>E$^i2_4dHa!s4%_i2`4dHl!s4%`!v$,97Q3cQ2nO1S:8!#Lh17O2S:9O2eQ!#P/%5O2S::g02@4!#e6$:;O6!sr&98!sb%:9O2S:<eQ90Q:<O1S:=eQ:=g02A:S:>Q94Q8|fmg02BES:?Q2d!za'!s1&58!$7g%FO1!s-+92O5S:@f4f3g02CGS:A!#3Q%94Q9FO3Q2a!#>7'!t2%O2S:B!#F}$58O2O3S:CQ2aQ3~!s+&!u-%:B!u-%9!uS$DO2S:EO2S:FO2f2Q:AQ:CQ:Fg02CbS:G!t/,!yI$1LQ9!|[&:H!#I#%LQ1]!#\k%S:Ig02D@S:J!s_$!#Dr%f0!sF$!{r$U!u7%f2O6g02D]S:KQ1FQ:IQ:Hg02E9S:!#I}$Q2zO3O4O6Q:AQ3~Q:EQ4S!s2'DQ4Sf0!#tG$O4g02E\S:MfmQ94Q:BQ:@O4eO7g02F]S:N!wJ'!s>$g02GbS:O!#`3%!#H~&4O2S:PQ8qfnQ:@!s;%2WO2S:Q!#[c2b!%AGJk!%AG=b!%AG<b!%AG<b!%AGEb!%AGBS:Rf0f@!#Uv;o!uo&SQ3cQ39O1S:T!xj$fo!vF&U!#4f%LQ:U!#VC+:S!#4@$012Z!#OG&LQ:P!zZ&V!#Uy1!%X2%!#Uy+:W!#Kn@:V!s`+9<O2S:X!#QB$!#L$`Q:PQ:X!#Lmf9Q!#P4,!#S9%!#Rw,9E!#PH%:W!#R]+!vi+Z!v~%!#7G$YO2S:Z!#R]F9HQ:U!sa%!v2%[!u@cofo!#O/%o!#RU/S:\O<f6O4Q:Z!#RX/pO2S:]!xF%fp!#RX$:^!xA&_!#RX$!sF-!#RX-:`Q9MQ:]Q:_!sI/9NO2S:a!yF%9P!sG$]!#R>%:!$+Z$!s1%Q:]!#R>E:^Q:a!v5cpfp!v5&!uf$b!#R>&!#Q]3:O4Q:`Q9TQ!#QE4!%\q%!vV%t!#O]-4_!#QB@!#Pg%!sT&9XO!#Q80!#Ot%!#Q-@{!tL/{O!#Q'0}!#G\/!sg'A!#O;+!#Pv&9`Q!#Pl/!#No$O2Q9a!#Pa1`!#Pa7!#O&&:cO2Q1YQ:c!#PW4b!#PW49e!u1%9e!#PB4d!#PB7|!#Oc$:!sD&!#P?0:d!#P?7}!sZ&e!tr&fQ:e!#P?1!sB+geQ:g!#L[%!#Nd&!#L[,DQ!#L[1!#NJ$O2Q9i!#LK3!#Nf&!#LK3!#Ni%:h!vK&h!wm0!#LK%!#Ns&!#LK,9k!vM&k!#L>6!#NZ&!#Ke&9m!#L14G!sJ3op+01H!#K|4!#N>%:ieQ:i!v-&!s:'j!v10I!v13!#N;%:kO2Q9p!v4,S:l!v7&!sH'm!v:6!#N>%:n!v:&n!v:0S:o!v=&!sN'p!v@1r!v@&r!v@0S:q!vC&!#NL%:r!#O^2!#Gm$!vP-S:s!vS&!#H0&t!#Oa2M!s?&u!s3$!s_,v!vf,!sI'weS:xQ:wQ!#Og?!#MD^p!#M>&VO2S:yO3S:z!#L@/!slA!#MX%p!#Lm'!#LkLQ4{!tD$!#DC$!uf%{O!#?3'{!#E<$4{!wV&!#LC'OO!%bo$!#LA3N!#@:%|!s}'!s;%!t$%}!t$,}!t$%:|O!#LV~!#LVl!s+$]!s+$^!s+$_!s+$!#L7,:QQ:TO2Q:P!u\,PQ:8O2Q:Q!u\$Q::Q!#Kw,!sZ%!$2q$:R!$2q%!sd':V!s\'!#vv1TQ2cQ:P!#vo%!tD$RO4Q!#Gf'UQ:UQ8qfoQ:@fp!#yo-g02HnQ1>!s1%IMS:~Q1>Q1~Q1=!#kw$;0Q34O3O3O2S;1!#FO2!$%k'o!#Gf,!+oK5!$yj1!%Wh'k!#u|2!s$&!ss@!$Hx=j!sv:!sx/!#H\/|Q!uh%;0Q2|!#H]6S;2!s/'3f1fQ!#H`7fq!wz$?O1S;4!|H%p!#HU$;5!xh+;5!#HU'fq!#HT7U!#HT$;6!#HT-:Y!#HM,;7!#A}@;6!sY$[!#HChUQ:[Q:\!#GM95O4Q;7!#GM+!ua+Z!uv%!~>$;8O2S;9!#GMI;5!#E3%<O2S;:!#D>f:b!#GF-;;O<f7O4Q;9!#GF/qO2S;<!x;+8yO2S;=!w:&>!#GF$!sF-!#GF-;?Q9MQ;<Q;>!sI/9NO2S;@!#GF';<Q;<!#GF%;!$c#$!s1%Q;<!#GFE;=Q;@!v-cqfq!#GF%!uf$A!#GF;;O4Q;?!#GF8!%|~&!vV$uO2S;B!#E{/w!#=x/!#?o&!#ql3u!#CL$;C!#GZ-;C!#GZ-9]!#GR@|!tX/|!#GR1~!tU8A!#Fp+!#GR'bQ!#GR'9cO2Q:c!#GJ1b!#GJ4!#Fh$YQ9e!#G?4d!#G?41b!#FK&S;D!u%%;D!#GJ3:!#GJ5!#FH%!#G@2e!#G@7~!vr&!&3T%;FQ;E!#G@1!sB+GeQ;G!#D8%!#FX&!#D5,!&4N&1]Q9jO2Q:h!#G63!#FP&!#Cz,!#FP$YQ9k!wD0!#Cj%!#FP&!#Cg-n!v+%9n!#G%6!#F]2!#Ca$H!#Ca2!#C^%H!sT29pp+01I!#G34!#F-%;HeQ;H!uy&I!uy5J!uy-qO2Q:!#oV4J!uy6r!uy&r!uy7K!uy5!#ER$!#Ek%;!,2k%;I!v-7L!v-8M!v-:M!sT2!t7%!#BV%;J!s3$!v;5!sF'KeQ;K!#3h%!#F`1g02IlS;LQ1FQ!&/W$2O2S;Mf1g02JJS;NQ1FO1O4S;O!#G1+!#om7Q!#ohflO2S;PO3S;QQ9xQ!&0,%!,:Q%2S;R!#mRH!s|$;RQ9vO3S;S!#ok/O7S;T!#ok_!tj&!t3+|O3S;U!thOUQ9~O3S;V!th2!#o?Bi2a4__x!#?U$!xx%!#oP0!v^$Wf1!#6J%Lf1!#od$;Xf0!#;%$Y!sV,1!sV&ZQ1Lf2!yC&!&:@%1LQ;[Q2zO2f1!#6z/127!s+$a!#JH$Pp+01QfxO!&,j$!#JO+!sC$!,:f%!s3$O!t/&\!t/,\!#hv$+01P!#JF~!#JF~!#JF2fpQ;4O2Q!#f20:8O2fp!#JD8fp!#JC%;!+y3$!sb,;6!sZ&!#JB1UQ2cQ:U!$B3&pQ;3!#JA-VQ;5Q8qfp!#jw$!$ax+RO!,77%;!#Ij+fe!#Hm,fs!s3/t!s3/u!s3/v!s3/w!s3/!$zP-fy!s3/z!s3/{O1!$Ey>S;^f2f`!#jP:!uH,S!uH+_Q!#jS&q!#H|%!#HE+;`!#jS+;_!#H}6;5!#H}%a!#H}-;8!#H}-b!#C\Aa!sY$:!#H}g;5Q;:Q;;!#H}96O4Q;b!#H},!u&'!~$$!&Cm$O2S;c!#HzJ`!#Fg%!$<ueqfqQ;A!$<n08O4Q;c!#Ht%9!$Dl$Lfr!#Hj%d!w#&e!$<d%!sF,!#Hj/fQ9MQ9VQ;e!sI/!#Hj$g!#Hj'9VQ9V!$<J&!%h\$!s1%Q9V!#HjFdQ;g!uycrfr!#Hj%rO2!#Hg;<O4Q;f!#Hg8!&E}$!xA%fv!#G51x!#?t/!#>3&!#i61[!#HZ-9[O!#i61^!#Fj/!sj'!#Hb0}!tS/}O2S;h!tV/p!&]u$!#Hh8b!#Hh2dQ!#i</!#Gh&iO2Q9e!#Hs1d!#Hs4!#H9$YQ;D!#Hs3:!#Hs5:f!u/%:f!#Hh4e!#Hh4!#Gp'!$6`1!s?'!#Hk1!up%!#Hn$k!s`&lQ;k!#Hn2!sB'meQ;m!#Es%!#H8&!#Es,FQ!#e}1!$IB%2Q9k!#E}3!#HG&!#E}-!#eg%9!#eg0!#E}%!#HG&!#Hx-o!v<%9o!#Ep6!#HJ2:k!#Ef4!$6_2:np+01J!#EY4!#g2%;neQ;n!uy&J!uy5K!uy3K!uy+r!uy4K!uy5;IO2S;o!y8$I!u|7L!u|5:u!y:&u!u|7!#H@2!te%!#Gx&p!v15N!sW2!|/%!#A'&q!s3$!v>5!sF'reQ;r!#3u0{Q4ag02JhS;sg02KTS;t!$Qt$L=S;uQ1FQ2rO2S;vQ!s?$Q!s:&mO2S;w!s4'lO2O3S;xO3g02LfS;yO2S;z!t,%Q!s/~!s/5s!tv1tO2S;{!s:1sO2S;|!s4'pO2O3O3Q;yO2!sk4!s`+|!si1qO2S;}Q;xO3S;~!sf+S<0!si&<0!#Ls&!#?a6!s$/!#lu'!#M6$!#M<-4O2S<1f2Q!#M7'f1!sA&3O2O4!#MBv!#L6$!$=[I!$=P$!#MF'S<2!$=P-!#O#s!#Nf$5O2S<3Q;PO3S<4!t|T<3!#oI+!tyv!#On%!ty%!,8j%2S<5!#NwHm!vn26!tsy!vU%!tcP!vU~!t`,!#T$I!w&%!t`N!uVA!#Uk$ZO2S<7g02MRS<8!wK/9!t,`<7Q<8!t{,!tya!{n$<5Q:yO3!#U+/S<:!$GYuSO2O3S<;!t>$S<<!wj$!#W&H!#Vt$<;!#Vt,!s$1!#W&@!#Vz$i2b4__x!%LQ$bi2c4__x4!s4$cQ!#:f/gQ1TQ;X!$Gd-1O2O!,ga,4!#W-$<=!sJ/4!sJ13!#Wn$<>f!$b_$f2f3!sH16!,kI$!#nx$f3f6!sE17!sE/Q1Lf5!sx&?f!%x@$1YQ1Zf6!s0+9!sP+9Q1VO2f7O2S<@!#Q?-f8!#Q4$<A!#}r$<B!sU&]O2S<!,ot'Q<C!#{U$<A!#GS2!s+J!#Yk'!s+$b!s+$c!#Yw$Rp+01Sp+01Q!#Rv'2!';v$vfwfxfyf|p+01@p+01BO!#YB$8!#SU721O!#SU%<D!#}v-P!uG&E!uG,E!uG&DO!#}v~!#}v~!#}v2;]!#V@$!#x40:8O2Q;]O!#}v8;]!#ZY&^!#ZY%!sd';a!s\'!#ZZ1VQ2cQ;5!#}v&;]Q;^O4g02N9S<F!#Z`%WQ;`Q8qfqQ:@!%}q$f3fTQ4yO;!,n+$!ss&W!ss$`!ss'!sP$O4Q!sn+X!#Sm%4O2S<GQ8qfrQ:@!&<~$f4fV!sx5XQ2cQ<G!sx'!sP$!tm$OGS<HQ!&_|7s!&kd$<I!&`#7s!$+`$<JQ!&`&-<Kp+01Y!s'$!sL%!ts%LQ8qfsQ:@f5fD!#[F2!$3V+Lft!sW&MO2S<N!zU'M!#[/'S<O!sM%3`O2!~h'!sg&Lft!&ad$<M!wt%<!$kg$O2g02PPS<PO!#[j5<L!#[j$<Q!#WV$<R!~f,!&u:%!#[t+<S!#Vf@<Q!s`+9<O2S<T!#[~g<LQ<T!#Websfs!#We%s!$E$/!#\{99O4Q<SQ96Q!wN&!wf&!#ND$S<U!#\sI<M!s^%!#\sftft!u9&t!$rj2;O4Q<U!#\z%;B!y#&u!#\z$<!$Lc$S<W!#~f%!sF,!#\z-<XQ9MQ;BQ<W!sI/9NO2S<Y!#~f+BQ;B!#~f&BO!#~f'BQ;B!#\zE<VQ<Y!v$cufu!v$&u!#\z=?O4Q<X!#\z59YQ9Z!#\K3`!#\K/`!#\K-;i!#\C?p!$kt+!sV$!s6$O2Q44Q9h!s^1A!#ZI+!#\4&;!'09,;jO2Q;F!#\%0!#ZN'!#\%-l!#=i$;l!#\%3!#Z@%!$oh4!tu%3EO2S<!'0i%<!#p#%<!''A3Q!sI&!$FO1p+01B!sj&!$qd%!#\K0!s<'!#\K4C!s]&]!sG%<]!#\H1!s?&S<^eQ<^Q:jQ:lQ:mQ:oQ:pQ:qQ:rQ:sQ:tQ:vQ!$@'$!#Yq$M!#Yq4NQ!#Yq';pO2Q;J!#Yg3N!#Yg5qO2S<_!vv$q!#Yg6O!#Yg4!#X`$!#?3&!#i%%<`!#Yt6P!#Yt7Q!yO&!#Yq2Q!#Yq7R!s<$!s0$!#Yn4!sC%S<aeQ<!}K$!$CCA!#J|[!#I},b!#I}Ag02PmS<c!t9X!$D=Ss!#Iu'g02QQS<d!sZ7f3O6S<e!#z8Fd4__p!''T$d!vp&!#Go$0!#<k/ZQ:!#AZ%:6Q1Lf1!#>|%fO2O2f!#GE-!#Fs&df0!#=S-p!$@t$WO2S<g!s6+!x=%h!#CB'<h!$d0%`O2O2Q<P!xy%!xk$@!#zK-!#?;,p+01S!sp&i!sp,i!$do$<j!sI+!#?:6!s@%!te%kQ!sf'<j!tP/!#GQ~!#GQ~!#GQ'!vK+<LO2S<l!vA'LQ:8O2S<mQ<I!v71<J!sR&n!s4$m!v,2!#Gz-2aQ!sx%<Q!sm1<nQ<R!sZ,g02R5S<oQ<K!#Bs%3eO:Q2CQ!#E+%!#FJ%YQ2cQ<L!#FJ%O3Q:A!tc$!#>V$!#@3%ZO2S<pO3S<q!sC+!sA&oO2S<rQ<rO3S<sQ!$k[$3~O2S<tO2S<u!#>b$!$ky-!s?%vO2S<w!sQ$Q:AQ<qQ<uQ!$jV$<pftg02S9S<xftO1O4!sH$sQ<!#@?%Q<r!s\%!t:$Q4SQ4SO4S<yO4!sR&wQ3~!sG&<v!$k&+<tQ4SQ!sN%S<z!s]$O4g02SZS<{ft!#Hi1ftQ<r!#I#7u!-&E'u!-&E0Q1{g02T\S<|g02U_S<}!$p+&Z!$p+'1o!$p+4!t5%<|Q<}!$pG3!sQ4S<~Q24Q<!#~Y%S=0O3S=1eQ=1g02VbS=2!uA3u!t{%!-+g;v!uH+v!-+g1=3p+01[!s'$!#D5%4O2S=4Q8qfuQ:@Q=0f7f0fSQ4yO<Q2CQ!sY&!yz&[Q2cQ=4!yz+g02WlS=5!#N?%\!s'$!%FI%v!%~`&=6Q8qfFO6!',P+\!sv&\Q!sC$!w5$!sl+]!s'$!sl&w!sl+7Q8qfT!sl/]!sl&]Q!sC$!t_&Y5S=8!sH&^fzQ!$%w-ZO!#UH%=9Q1Lfx!uv&:Q8qfxQ:@f:fjO:!-=4$!t'&^!ui$:!$,T&zQ=9O4!sB&_!ts&y!ts&!#PT%@!{B$!&%u$=!&02$@f0!sZ&`!sZ&z!sZ/!'0R&Q6@!$Pd%|O2S=<Q77O2S==Q!&0y$!%u'0f2!&lQ-@Q80!s8$81Q2s!&PO&8O2O2S=>O3!%v7=0f2!tc&}Q3cQ31O1S=?!tk%!ss$2!tT$@O3S=AO2S=BO!&0K&=C!&0K2|!&Ui&!sA%!&/-Af!&AA+f}!&Wn$2Q!t8%D!u$7!tI,!w&%Q80f1!tK/!si%S=E!sl&FO!&/7+f1!u]&|Q!uU%S=G!sM&HQ=FO3Q!&//$=A!&//+!&-},f3!se&~!se+I!se$O!&-z2=BO2Q=D!&-z2f1Q=!&iY%8B!s6$f|Q!$2C$!$V^={O2S=JO1S=KQ!$T@'=LQ31Q3]Q2sQ=Ef;!v+$!%~=/3]O2S=MO2S=N!ux$!%QE+!sc$O2Q=M!&Wg53]O1S=O!%~5+=G!va&;Q=EQ=G!&WR9=<!&WR+=PQ6]!xx'!%}~5f1Q=P!zy2!s9$!zgA=HO2S=Q!%}x7f1Q==!sy5=!sy<!sn%!%rO$=<Q7BO3S=RQ6_Q=<!&W^07}Q8R!t1&R!w7$>O5S=SQ!tY/!s5$!%}\2c!%ul<!%uD08_!%ux,p!$7P$S=T!s;2Y!%tx+!&{30y!|E$5SO4S=U!sX/!xr$V!%vZ8=!'0%'=WQ79!sE2p+01M!sG+X!%xe0_O2S=Y!uA9!sK+Q!sd+Z!t@'<O2S=[!sR6O!sR+\!t6/[O2S=]!u59!up%z!up-^!s_,UO2S=_!t76!'-\'=`!%zYG!s_+R!%yp&!tL/}O2S=a!w\4p!$C$$!sV$O4S=b!s=,\O2S=c!uH>!#4t%!%{3/!sd+VO2S=d!t<6!'8''=e!%{[?^O!%{[:!v{7v!tQ,7n!tD6N!tD+f!tt/ZO2S=g!t#?x!uR6TO2S=h!t46!ze,i!%/x&S=jp+01aQ!&'_$`Q2^f2!&-]S!$ed-!$e24A!'Ez$=!$e~,S=l!$e99!sI-m!&-o%=mO2O3S=nQ8XQ6h!&PA&]!&-h+!st$!&-h+!&`q-!tD$!&`S%4S=o!&-m%!um'!$g=5AQ7oO1S=!&-u-=q!v<'Q=A!&-u,=rQ!&-u-=nO2S=!'5z'!&-u%8ZO2Q=s!&-u2=n!&-u@!tz$O4O2S=tO!&-u,!s^$=tO3dQ!&-p/f2!#7&&aQ7BO3!#6^$!#<q%!&-mR=iQ=h!yn%=gQ=^!yv/^!{X3SQ=[!{C&9Q=!&_w1`O2S=u!s}'bQ!}j+=WQ=dQ!|u%!#3DC!#7h/!{b&~O2S=vO2Q=ZO4Q!#7C:!#AK-!~j9WO2Q!#7>-!~L6_!~LPw!~L0=\O4Q!#6z'=UQ=_Q!#62&!&/T$b!x#&8Z!&/T'a!&/T:=rO2S=w!&/T$=wO1O;Q8b!#FB$}!#A9>=!}:$x!#A/,yf<!&#/$;h!#T=$!#F3%dQ=!%g_$!#XS'8hQ1Jf3Q=IQ29fFQ4SQ8j!s9$f~!tB@aO1S=z!tB-{!#BK%7?f=Q!#B,4{!#B,-!%vU$=OO2S=|!%vU/!tY%7;!#?v$rQ1Jf!vg$@!t[@vO1S=}!t[-~!#D$&9f>!t[6~!t[/=|!%n%0f4!#FA$!tE%!#IZ%7;!x+%@Q8w!sf%Q29O3O4Q8xp+01AQ;4Q=?Q3c!%Dg%7;O2S>0O1S>1!%mp2!sW%!t$$2Q8}p+01B!sf&>1!%mq2!sD%=?O2Q>!x#'!#Un%!#g@&=?O2S>2O2Q!%mr'>!#}?&C!&{?%O1Q92Q!%m%+s!$R_1p+01F!sp&3!%m+7>3O2S>4!#u\4!sc%E!sc&5!tu$S>!$tT/!sI'2H!u=/S>!$t^A>6!sc/!sE-2HO1S>8O2S>9!s>/>1O1S>:!#v4d>5Q>9!skbp!'[E'!wv%p!'%y%=?Q>8!%dER1Q2H!xe&!x?$<S>;OBQ>1Q>:!s>&!un$!xm&1Q>:O3eS><!#w@02O4Q>!$w<,>3!wj&!zV'!t,%S>=O2S>>!#wNI>3!sd+>8!wCd!so$!st%!vV+F!vV+>;!%kF'>>!$wL-p!&s&%>?Q!#eT'GQ;4O2S>!$vg$S>A!#`-$!sI1!$b/$!#wm$>BQ9MQ>?Q>A!sL3!tt-lO1S>CO2S>D!#x$'>?Q>?!#x$%>?O!#x$&!s=$!#x$E>@Q>D!vWf!%^g%!vW+!v0$EQ;4Q>C!z2S?Q1!%sq%!vB$O<S>F!%kY6>BQ9SQ!#5C$G!yo'!~c$H!$W+1p!$Nj+!wz+JO2S>IQ44Q;o!#x=0!$xd2!sd%3EO2S>J!#yf->JO!%kU2p+01L!sR&K!#x4/!t+'!#y{3!#s:$S>L!tj,QO2!$WF2S!#u1/!s+%S>M!%ka$p+01N!tD&N!#zH1!sD%O!sD&OQ!$Wc->O!#wd$>PO2Q1b!s6'!#zh0!s;&!%kg4p+01P!s~&Q!so&RO2Q1YQ>R!#{$3!sI&!#{$8!+Rl$S>S!sm&T!w&%>T!#{$3!sI&!#{$5R!sj&U!sj&V!#{'1!s?&!#{'5!+EL$S>!%pz$S>XQ>W!#{-1!sB+YeQ>Y!#zb%X!#zb4YQ!$UU1!+&@&!x5&!s5%S>Z!#zy3!s@%!%?S5!+'P%>[O2S>\!v|$[!x{0!#{-%!sN%!#{-5!sT%S>!{e&>]!#{-6[!#zX1!u4%!+70%>^!#{14\!sW2!t:%!+%k$S>_!s3$!#{44!sF'`eQ>`!ve&]!ve5^!ve3!+9J$S>a!vh+!s8'b!vh4^!vh;_!sY&cO2S>d!vh$c!vh7_!vh;!+:P$S>!%J0%>e!vh7`!vh8a!sa&f!vh5a!vh8b!sW&g!s3$!vh5!sF'heQ>hQ!#~sW!$y$\!$Rk+!%jfx!#>K$iO3S>j!$z4$>kQ9xQ!%jPI!%jE$>j!$J6,!%DXJ;W!$I1$!%j15!tc%!+6v&!#Ex,lO!#~k1!$FN$ep!#9]$!t7$!%Dn3d!sv&m!sv5mO!$Ea~!$Ea~!$Ea2>5Q84!uT25O2S>n!%ib+7<O2S>og02Z<!'D'$>p!$Eq'>!%n8%>nO2S>qeQ90Q>qO1S>reQ>rQ:>Q>3Q>1p+01FQ!%i['!vy%s!s4'IO2S>tQ!%ia7>uf4f3Q!%i\'>3Q>=!%i\1!t1$O2S>v!#F,+IO2O3S>wQ!%i_4>v!u'&4O2S>xO2S>yO2S>z!%i_&>wQ>zQ!%iZ'>3!xr%1LQ>=!~5&{!t8+1LQ2!$i@$O2S>|Q!%iX-:{!z~$U!u+%f2O6!#}t%>|Q>{Q:!#H&'Q1]!%iJ/>y!#}F+>x!%iJ/Q:M!s\%>3Q>vQ>uO4eO7Q:N!w0/>u!$}>&f;!#F&'!#NH$}Q7;!s6%>u!u8&!#pD/!sB$!%F8,8!&Jl3y!&Jl3=K!sk2Q!&Jl2p!#Q'$!&Jo@y!+q9;p!'hW$!sY0!tZ&!&Jy;y!&Jy<y!&JyAy!&JyAy!&JyFp!'tQ%>~O!&G~4!sC&!s>4!y{$~!&K3@y!&K33=}!uX6!&K-1=z!s/'x!sw6!&K-G!x3%3AO2S?0O2S?1!u87?0!uN:?1!&K1C!$?V%!ul13!wZ'!&K1:y!&K1<y!&K1m?2f0fM!#Xy7!|_%8yO!#YW&H!||%?!#SO&LQ?!#Y6+!|q'!#Y&3>}!#4w$?4!#Xu4G!#Xu2?5!#PJ@?4!sc/>8O2S?6Q!#XUg}Q?6!#QLl>E!#Ts,!#Wb%!#WH24O4Q?5!#WH+?!#WH2H!#9K$?7O2S?8!#WHI?!#WH&H!v>&!#Z{fH!sw%!#Sr'H!#WK/S?:!%/~%?8!#WN2IO2S?;!yh,I!#WN$?<!x_&=!#WN$!sI1!#WN-?>Q9MQ?;Q?=!sL2>CO2S??!#W>'?;Q?;!#W>%?;O!#W>&!s=$!#W>E?<Q??!vJfI!tl%!vJ+!ux$@!#W>%!#VU4:O4Q?>Q>GQ!#VB7!%eV&!vn'L!#TV-;J!#UA2!#VG0!#Uf%!sT&>KO!#V:0!#Tg%!#V,CS!tR2SO!#V&3U!#LC/!sp'A!#T1+!#Ur&>SQ!#Ue/!#Sb$O2Q>T!#UZ1S!#UZ7!#Sr&?AO2Q1YQ?A!#UM4U!#UM4>X!u7%>X!#U54W!#U5:T!#TS$?!&oq$S?C!#U51!s?&!#U55U!s`&!%0?$S?EQ?D!#U51!sB+FeQ?F!#QN%!#SW&!#QN,[Q!#QN1!#T8&Q>]!#Q>3!#SY&!#Q>3!#S\%?G!vT&G!wv0!#Q;%!#Sf&!#Q;,>_!vV&_!#Q-6!#SM&!#PU&>a!#Py4^!sJ3cp+01_!#Pl4!#S1%?HeQ?!%P\&!s:'I!v10`!v13!#S'%?JO2Q>!%5#,S?K!v7&!sH'L!v:6!#S-%?M!v:&M!v:0S?N!v=&!sN'O!v@1g!v@&g!v@0S?P!vC&!#S<%?Q!#TN2!#U_$!vP-S?R!vS&!sA%S?S!#TQ2!'BB$S?!vP$!&Hm'S?U!vf,!sI'VeS?WQ?V!#4r%!#TZ2!%Pa~;R!%$U$?X!$ws/!saA9w!${q/O7S?Y!#U=`sQ!%P8->iO3S?Z!tZH!s[%?Z!#U_$?[Q!%P8P!s+$!w|%!#U;'!$Ty%TQ:3!$wi$S?\!sB&<fQ1Lf2!#>+%!#6i&LQ?!#]Q%?^!%Om@gp+01fp!%5;&!%Op3e!$eV%!s3$f!t5&_!t5,!|t%!sP$O!#U]~!#U]~!#U]1p+01F!#F;$>!%up+>}Q84!u`%F!u`$Q>oQ!#UQ,!s^'!$#$$?!+16$!sh,?4!s`,!#|5-;Q2cQ>}!#|',FQ?2!#Qd'<Q?3!#QW%HQ>u!#Fz+WO2S?`!#LU2z!&;xIp+01D!&;{=z!&;{<z!&;{<z!&;{Ez!&;{C?af1fG!#|p>H!uu&b!%PI&p+01I!#K$%c!zZ,c!#}8+?bO!#J~5?!#Xw%?d!#J~-?7!#Jt-e!#D$Ad!sY$9!#Jgg?3Q?9Q?:!#Ik95O4Q?e!#Ik,!ub'!#Ik&I!}V&fO2S?g!#IkJc!#G<+8O2S?h!#FGl?@!#Ia/i!%rW%?g!#Ia%>I!|I,J!#IT%!$`G$S?k!#y|%!sI0!#IT/lQ9MQ>IQ?k!sL2!#IT$m!#yl+IQ>!&f6&>!&f6+!s=$!#ITFjQ?m!v3fJ!tl%!#IT'JO2S?n!#IT;;O4Q?l!#IT;!%hA&!#H$&M!#H$$<_!#89'!#IL5!v@%M!#E9%o!#IY-?o!#IY->P!#IQCT!tO2T!#IQ4V!#AE/!sp'A!#Ho+!#IQ'UQ!#IQ'>VO2Q?A!#II1U!#II4!#Hg$YQ>X!#I>4W!#I>41b!#HD&S?!&\t%?!&\t3!#Hg43D!#H>&!#I92D!#I9:V!v~&q!t<&rQ?!+x21Q!sB+seQ?s!#F1%!#HQ&!#F-,\!#F-+>^O2Q?G!#I/3!#HI&!#Es,!#HI$YQ>_!wG0!#Ec%!#HI&!#E`-b!v/%>b!#Hz6!#HV2!#EZ$_!#EZ2!#EW%_!sT2>ep+01`!#I+4!#H#&teQ?t!uy&`!uy5a!uy-fO2Q?M!uy4a!uy6g!uy&!&fl7b!uy5!zp%!#Gd&!%Pr%?!%Pr7c!v-8d!v-:d!sT2!t7%!'ey$S?v!s3$!v;5!sF'weQ?w!#3t%!#HVT!#G,a!&:M$!#FwI!#Fi%p!#FiX!#FP'!#tn'WO2S?x!%:n$!#FX&?^Q?x!#FN>hp!#FS&P!#FN3!#FD+!t%$y!%;q-g!#<%%zO!#>E'z!w~%?y!#FW~!#FW~!#FW2Q?`!#Ah$!#e]084O2Q?`!#FS8Q?`!#FQ&a!#FQ%!sd'?d!s\'!#FO-<Q2cQ?3!#FO%Q?`Q?a!#FM'=Q?c!#FM%I!#FM$!$JB+iO!$j0%?{!#Dc%1}f!'ER+1}p+01K!s62L!s62M!s62N!s62O!s62P!s62Q!s62R!s62S!%ofA?|f2fF!#F;:!uc,j!uc+}!#FC-J!#FC%~!wf,~!#FC,}!#FC7c!#FC$@0!#FC/f!#FC,@1!#@o@@0!sY$h!#FChcQ?hQ?i!#FC96O4Q@1!#FC,!ub'!#FC&J!$jX&@2!#F@J~!#D$+!$AOh!#C0%?n!$AE08O4Q@2!#hu2KO2S@!/~8$!tT$K!#FG$@!#ns$S@5!#FG$!sI1!#FG-@6Q9MQ@3Q@5!sL2>CO2S@7!#FG'@3Q@3!#FG%@!}=$!s1&Q@3!#FGE@4Q@7!v=f!&/m%!#FG'KO2!#FD;<O4Q@6!#FD;!%4Q%!vk+NO2S@8!#Dv+<!,Dd1!#hu3N!#FB->NO!#hu1Q!#DI/!sj'!#FJ3U!tU2UO!#FJ3W!#?-/!sp'A!#Ep+!#FJ'WQ!#hu/!$<:%@9O2Q>X!#FU1W!#FU4!#Es$YQ?p!#FU3!#Es'!#FU,?!%OD%?E!#FJ4D!#FJ5!#EO%@:!#FM2q!#FM:W!#FM$@;!s`&<Q@;!#FM1!sB+=eQ@=!#CR%\!#CR4]Q!#eU1!,>u&Q>_!#C\3]!#C\5b!v:%>b!#C\6^!#C\4>!#S&%>c!#CO6!#F%2?J!#CE4!$;#2?Mp+01a!#C84!#fb%@>eQ@>!uy&a!uy5b!uy3!uA'Q>g!uy4b!uy5!#Eq$YQ?u!uy7c!uy5?!$E5%?T!uy7!#Et2!tb%!#ET%@?!v-5e!sW2!|+%f!sW&!~~$f!v;5!sF'AeQ@A!#4$0!%m6'~!%l_$@B!s:&!s/~!s/=!%ng>!%qg'}Q;w!#>2&!u'&C!so'C!%ndZMf!s1'<1f3!%n_+O4!&<o}!%js$BO2S@D!&;|$@EQ!%lnR@D!#Ij'Q!%i?u!#ly$!t`,!%oyz!up%!%l1O!up~!up,!t`,!%n{z!t6%!uC+!vEG!#p{,Q!%l:d!tI,!srB!%mPD!%k|a!%kX$!#RQO!%kXa!s+$!0Aw$!%kH6<>!%j|-!%jZ12!#Dw%!sG,2!sG-<?!%k;+5!s>/=!%k4+!%ku15!%k4$7!sv&Lf7!0W`$!se&YQ1Zf8!s0+7O2Q!%jx'!%jc&2HO2S@!#Bs&LQ@!&-y%!%jcvhp+01jp+01i!%j++I!#q]$Mp+01Np+01!%QQ$p+01Qp!%Jj&Wp+01Y!%ju@!'|h&S@G!#V&-h!uY&H!uY,!&0J%@GO!#V&~!#V&~!#V&3{!#V&%!#p_/!#V&${O!#V&9{!#V&&|!#V&&!sd&@0!s\'!#V&-=Q2cQ?c!#V&'{Q?|!%i}&f>Q?~!#V&%JQ>u!%jm'F!%is0f>!sk$~!sk'!%jj/f?!#Ma'=?O2S@I!sx&KQ>u!%jm'!sx3?Q2cQ@I!sx'!%jj%Q!%je9!su%3`O2S@J!%FE6!sG%2WO2S@KQ!%jk-@Lp+020f@!sL&L!tt&M!tt&LQ>uf5!#VN4!#D:'!#l=&!s]%NO2S@O!zQ'N!%jq+@P!t/+!%R`:L!%jw$@!,g9%@P!#QS%Q!%jr8@M!#Vs%!%jr%@!%jr+!st&!$B;0@!%juA@Q!sc/>8O2S@T!#W5g@MQ@T!#RRe!v^'!#I=&L!$?m/!#X;99O4Q@SQ96Q!w^&!wy,!#3I$UO2S@V!#X6I@N!sd+!#X6iM!st%!uK+M!$r_2;O4Q@V!#X@%@8!yF,N!#X3%W!xN&X!#X3%!sI0!#X3/YQ9MQ@8Q@X!sL2!#X3$Z!#X3+8Q@8!#X3&8O!#X3'8Q@8!#X3FWQ@Z!v:fN!tl%!v:+N!#X3=?O4Q@Y!#X35>LQ>M!#WZ3S!#WZ/SO!#WZ,@9!#WRC!$kN%1!#WR&XO2Q44Q>\!s^1A!#UU+!#W@&?qQ!#W@'@:O2Q?!&BC0!#UZ+!#W5,@<!#>,$@<!#W53!#UL%!$oK8X!#V4%!&KW$S@!&[E%@\!#WM3!sI&!$A<5Y!sj&!%jU%@!$k_1Q!s?&!#WZ5Z!s`&!'^<$Q@!$>31Q!s?&S@`eQ@`Q?IQ?KQ?LQ?NQ?OQ?PQ?QQ?RQ?SQ?UQ!$:j$!#U$$!$;%%@a!#U'/eQ!#U''@?O2Q?v!$>H,@b!#T|%!#S\&c!#U#/@@!w#&!&Mk0S@d!#U&%!#SB&e!#t^5!#u4$S@!&Lf%@!&Lf0S@g!#U=%!sN'h!#U@2!'4W$!$>H-@i!#U@%!sA%S@j!#UC2i!s?$!s0$!s\,k!#UC+!sF%S@leS@mQ@l!%g|&!#tpV!&f1-!&7E[4mg02[BS@nQ!&9T+\O2S@oQ1=O3!&7`$!sD%@oQ1:O3S@p!#KYJ!%m6BQ!%m1\!$lC'!sSA!$mE$!$?U'4rO!&<w,!tcn!t0,o!vQ%!tnP@!'48,!%nt94O6S@q!#M`+!#MVK!%nx'FQ;!'kv$Lf1Q!%JE$`O!#Kv&!#A/0ZQ1Lf3!#<x%!'9\%1LQ@!&rT$S@sQ1Lf4!&,_84!#Af%!s]&@s!#;-%f5!#LS;!#L50df0Q<Pp+01kp+01lp!#K_&Yp+01Z!%Yf%!%oP6k!u$&t!u$,!,|C%@!$=w&j!#Cn;j!u-&!sc&@u!#Cn0!%oM~!%oM~!%oM2@MO2S@v!v>'M!%dM$@wQ@J!v41@K!sR&x!s4$w!v,2!#LR-2aQ!sx%@Q!sm1@xQ@!%oM,Q<oQ@!#GI&!%oH&!#Ia%Q80f@Q2cQ@M!#J}%!%oE$<wQ!%nP$!#6e$@UQ@UO3S@y!s:,!#Dg'IO2S@zQ@zO3S@{!%ny$@|O2S@}!%ny$<zQ:AQ!s4$!s/$yQ@|!%3$%@U!%nc$!s^$!s:'zO2!%n>%!%n;%Q<{!t:%!#L:0p!$[Z$!#G0%!%k|8@UQ@zO!%n8,Q<|Q<~!s/'}Q>sQ!$tJ4O4!%mQ/@~O3SA0eQA0Q!%mL3!th&!v+&!%mR:p+01N!#KL$!s3+!%mX/A1p+022fB!sF+=?O2SA2!#N:%NQ>uQ@~f7f0!#P/$<Q2CQ!s\&Q80fBQ2cQA2!x5,!%le&23fC!%Es+O!%e9&A3Q7;!%mS/23Q80fCQ!s@$!si14fD!si,P!si+4!si44Q80fDQ!s@$!si%8Q1JfEp+01RQ<!#B#&Q!uT&5!uT&QQ>uf:fF!%m9,fE!uG$5!$Ji,RQ<DO!t0$F!t\,R!t\&!#R{%@Q!%m//fG!sP,S!sP/!%b+,29!%Py<!%Q,1Y!%P:1iO2SA6!s;2oO!%b+8!vZ$O2SA7!%Yo&A8!s^-23O2SA9!%PX=!ue$O2SA:!sg+;!%b?8c!sG+<!%T,/25O2SA=!%Qj=p+01g!sd+>!tM3!,tk$A?!s\6e!s\+@!t@/1O2SAA!uLBQO2!sd+B!sy,kO2SAC!t:6a!sT+D!%]O%AE!%bOJh!sb+F!tU3TO2SAGO2SAH!s_6f!s_+IO4SAJ!uZ,!v2$K!uZ>Q<k!uX+!sw,lO2SAL!t86b!t8+M!uS%N!ss0!#aJ-4O!,$R,AO!ur>!u],MO2SA!%dv&SAQ!%bc8d!sG+R!x>/0O2SAS!t0BOO2SAT!sg+U!s|,jO2SA!%Z:'SQ=u!sJ&WO4SAX!%XT'27Q=qp+026Q2^f1!,4@V!-dZ+AYO!%b,2A!,3%$DQAZO2O3SA[Q!,3c:!sd$!,3c,!%bH']!s<'5AQ!,3y$!,~{&3SA\O4SA]!,3t/!zb/ANQ!wt2AQQAHQ!w3$ASQ!v%1!xf&!'L&,!%bn+SA^O2SA_!vK5!,3Y1A[O2SA`O!%bm0=qO2QA`!%bm2A[!%bm@!uQ$O4O2SAaO!%bm,!s^$Aa!,3YVAWQAV!|1%ASQAB!z4/!t7$b!z43A?!yS&cQ79!vY$O4SAd!s],6!#71'AJQ!}X+A;QALQ!|j'eO4SAf!#3DA!#83/!{N,UO2SAgO2SAhQA>O4SAiQ!#7i?Q<g!~g6mO2SAjQ!#7S$SAk!~L<5!~L0l!tz9!tr2NO2SA!-$k&SAnQ6>QA@O4Q!#7<'A8QACQADO4SAo!z5,8Q!yk%7!%lt/!,4T-cQ7dQAG!+v~+A\!#@[$pQAGQ:G!t'$p!u>+p!$Sl$ZO2SAqO2SAr!sM8!%{>%AGO2!#V<%QArQ7f!t8$A!t2$Q6]!ss,O6!%6T&!ul&O1QAq!sF%<x!#7~$1O6O6!,6M'!t8+A^!%3t%!s<$!,E@%2RO!&%A-;Q2RO!%jk&A_Q7!uX$sg02[e!sg+!,C%&AsQ2R!,C%12:!w-'!y|-AkQ!x-2AnQAh!w`+!wO%SAt!wR?!#5d3!'Wt43!s%C!'X=:1SAu!s95v!#64&v!#5<$wg02\oQ!,Rr+4O1!#68,u!#68,2!%rV$AxQ2IQ56Q!s/$!sl%yO2SAz!,Ro5!~&'!wI$SA{QAeO4Q2^QAtO4SA|!v9%2\!ze7SA}!#5U0wO2SA~!#5U1A_O2QA~!#5U3w!#5UAz!#5U&B0!#5U/wO1QB0O3dg02][!#5Q8!uL+AsO2!uI0!uF%!z%+5@QAx!s2$y!|f$B1!}F9!t5,!v1'!sPBA}O2!#7FTDQAC!#7F%AQA;O4Q!#Dy2SQAH!sH%79!{1$O4SB2Q6>!si'!#5u,AcQ!#5J+B3O!%rRB!#8j&!#551VO2O2SB4QAFO4Q!#8r4!#6I0p!'?]$WO2SB5!#705nO2!#9>%!#7&;6O!%r[9AUQB4QAIO4!#9a,B!#9a+O4SB6!xR%9!wg&8Q2^f3!#6Y5AsQ2Rf0O5g02^fQ!wk;B2QA{Q!v['!t++f0!t'>[QB1Q2\g02_oQA^Q2[QAxQAy!#T,%2[O2O5O4!tI$a7Q1J!#y];!/,'%B7!#RP4<g!#yP/B8!tf%2QB7Q!$pu+LQ2!'r|$!-mY&SB9O!$q>-N!sG,!/?Z%B:!$px0SB;fhf8f!#8%$FQ3f!',r$bGSB<!u0<U!u0&=!u05B5!u0/QB=f0!#8]%T!$If5V!#oc1VO!$H73X!#je/!#ld&!#q90!#oO&!s^%?qO!$Im0@!'}=Ep!$E8+!t\+]!#qA%d!s^1A!#n,&!%bF2[!#nd$B>Q!$Ih-B>!tL&Q1b!s3,!#q^-!s;&!%bC8\!s{&?!#oH$B!#mu%B@!#qv3!sI&!#qv8]!sm&!%4S$SBB!u_%BB!#qv3!sI&!#qv5!-m:%B!'`o&!#qs/!s<'!#qs4_!s]&!#tn%B!%4-2!s?&SBEeQBEQ@aQ@bQ@cQ@dQ@eQ@gQ@hQ@iQ@jQ@kQ@mQ@!+Kr&!#nW$!#qp/jQ!$Gu1!+f%%!%^w&!s5%SBF!$H&3!s@%!%1K5!'^7$SB!%4_%B!%4_7!sK%!#r05!%Y$$SB!$2|%BH!$HD6!%YM%!#r&1!-h_&!$HA2m!sT2!t7%!'>4$!s0$!$H>4!-i1%BIeQBIp-0!&^iD!#mf9!#n<:e!#n$A!%/g$!&]C+!t-R!t'AtQ!$h8-Q@qO7g02cR!sZ7O5O!'|%C!#nA$i2e4__p!#8D$e!vS-aQ1gf1Q1TQ4|Q4|!yt$!s;$!s9$}Q4{!&^@$Q3~!xX&!&^A'!s+$ef0!yw$`!|-%2!-c]%B!1l}&LQBJ!-ch$BK!yD$!sK$O!$i6&!t9+!#f<'o!sg&L!s\&M!s\$!z,$LQBL!to1B!#eD&!+>n$!tB&`!sN'!u&%!#mO~!#mOiQB<QB8QB7Q3fO3!,0C&B;O1O1g02d6QB9QB:O2O6O:!//@%2QB7QB;O4!#:%5W!#8K1W!#:%->Z!#9w@!$%q&!sT%@;!#9w-@^!#9oC^!tJ2^!tJ0e!sf3A!#9$+!#9w&B?!#9j0?!#9j&B@!#9b1?!#9b4!#8[$YQBB!#9J4A!#9J7!#8;%SB!$8o%BN!#9=4C!#9=4B!$|$7B!$|$;!/#G$SB!%w'%B!'G`1Q!s?&SBPeQBP!#8d%e!#8d4f!#8d2f!#8d&@@!#8W3f!#8W4!$&n$YQ@f!#8J6g!#8J:!$&P%BQ!vC&Q!#8J6h!#8J7i!#8J9i!sT2B!#;<$!#8@4!#;/&ReQBR!v8&j!v85k!v83!'rE&QB!%#A4k!v85!#:v$YQBH!v87l!v8;!+s7%BS!v8&S!v87m!v88n!v8:n!sT2!t7%!+Hi$!s0$!vB5!+I-%BTeQBT!#;VA!#9xB4q!#9x,!%p}D!tq$!#8z$3!%pE,21!+60+!xN%K!#8s'2WO2O3!#7@~!#7@j!wG&LQB=!-q_$B5!&a?%!#GP&V!$$F$1!-qw%f5!-qt3p!$Gn$!%?fK!/C9&SBU!%?i5!st&!%?l9!sD&!%?o9!sD&!%?rB!sM&!%?uABVO!'AT$Tf>!#=W+V!%G=$!#=T$W!-r:+f4QBW!t66J!v7NS!%Bw<!sq&!v4>J!v4@J!v4IJ!/=8F2eN!xw$p!#<y$!sk$!%pC-XO!%pC=!wB%!,iq5A!$}h-!v@'vQBU!%p4:!sp&!%p74Ag!yk;!%p09!sD&!%p39!sD&!%p6>!sI&!%p9>!sI&!%p<HRO2SBX!%m10A:!s4/!#ZK'BX!%p2?!tE&!,<B4A!,SL0!u_-!,ir4AT!wa/Am!t4;!%pJKT!%pJ$BYO2SBZ!%oi6BY!%pJ9BZ!%pJ@?C!%pB5!tn&!%pE9!sD&H!#3x?!%pKkB[!s{,!#[Q&\!s9,!#[C&]QBVQ3`f@f2f0Q!/ns&!#Ga&[O!/ni'O<!#7?&p+01Wg02fbQ1|QB[!u{-LQB\!~v0NQB]O2QBV!tf&4fwf6fIf7f?fHf0f:f9O8i2f2D!$7]$fi2g4R30!#9j$g!#9j$i2h5R30M!#;N$hOBi2i3sf!#:H$iOBi2j4Heqm!s6$j!s+$0i2k2ST!s2$ki2l2W!#:F$li2m5R30!s5&mi2n2MU!s2$ni2o3dW!#;L$oi2p!tB$!sB%pi2q3GO!sv%qi2r2Z!tL%ri2s2F!#;+$s!u&%i2t4R30!#;d$ti2u3dS!#<O$ui2v4dHP!#;a$vi2w9diet_hull!s9$wi2x3dHd!s3$xi2y3dH!s@%yi2z3dHa!s3$zi2{2C!vA%{i2|2M!#=3$|i2}2H!#=i$}O!s-%i!s+$ji2~2m!+pQ$~!s+$k!s+$!t'%!vW%n!s+$o!s+$!/6V$q!s+$!+qX$si302Z!wk$3!sn%!wc%u!s+$v!s+$w!s+$x!s+$y!s+$!#A$${!s+$|!s+$!tf+!s-C!s+$!th%!t\%!x{&pB012gi314R30MpB0131!,<^$n211100001012!s/$0!$Tb$!sZ%t!sL?212!&3^$!v0%ni323LO!s?$32i331K!t8$!#c=$f!s2$!t&%r!s+$qi342SI!s>$4i353PV!s3%5i362SS!s2$6i373PV!s3%7i382P!s2%8i392S8!s2$9i3:2SH!s2$:i3;2S!t6$3;i3<3PV!sK%<i3=3PV!sL%=i3>3PV!sM%>!t]$si3?4LOSP!s:$?!s:$k!s+$|i3@4body!s@$@i3A3fs!s{%Ai3B1B!s1$Bi3C1!t+%Ci3D1!sn%Di3E1W!s1$Ei3F3st!tB%Fi3G3wb9!s3$Gi3H1w!s1$Hi3I2ml!s2$Ii3J2w!vK$3Ji3K2lv!s2$Ki3L1!u|%Li3M2p!s=%Mi3N2lo!s2$Ni3O3fs7!s3$Oi3P3fs6!s3$Pi3Q3fs5!s3$Qi3R3fs4!s3$Ri3S3fs!wu$3Si3T3fs2!s3$Ti3U3fs1!s3$Ui3V3fs!u=%Vi3W3fra!s3$Wi3X2t!t5%Xi3Y2t!t4%Yi3Z2t!t3%Zi3[2t!t2%[i3\3s1!s}%\i3]3s1!s}%]i3^2s!v;%^i3_2!w5&_i3`2a!uL%`i3a2a!t<%ai3b2a!t<%bi3c2a!t<%ci3d2a!t<%di3e2a!uG%ei3f2a!tG%fi3g2a!tF%gi3h2t!sJ%hi3i2t!sJ%ii3j2!x$&ji3k2tp!s2$ki3l2g!s2%li3m2s!s2%mi3n2!v4&ni3o2fc!s2$oi3p1F!s1$!sO$2\i3q1Q!s7$qo").
Qed.

(** the pointer arithmetic sym_buf = pending_buf + lit_bufsize and sym_end, as the walker writes them *)
Lemma init2_seg5 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H B : Z) (fs8 : word) (body : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegs m pv (zs_st S) -> rw_cells psegs m S (di_s4 body pv wr wb9 ml W P H) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 -> 0 <= W < 2^64 -> 0 <= P < 2^64 -> 0 <= H < 2^64 -> 0 <= B -> B + 2^20 <= 2^64 ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> (S + 5968 <= AddrP.img_lo \/ AddrP.img_hi <= S) ->
  ro_cells psegs m AddrP.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrP.d_z_errmsg)] ->
  ro_cells psegs m (addr! (AddrP.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)] ->
  (* a NULL among the four: the failure tail at deflateEnd's entry *)
  (forall m1 : mem,
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegs m1 pv (zs_fail S) -> rw_cells psegs m1 S (di_s5 body pv 666 wr wb9 ml W P H B) ->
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
     rw_cells psegs m1 pv (zs_st S) -> rw_cells psegs m1 S (di_ok body pv wr wb9 ml lv st0 W P H B) ->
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
  unfold zs_st in ZS. unfold di_s4, di_x in DS. pose proof FR as FR0. unfold di_frame in FR. pose proof (proj1 ST) as LO0.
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
            rw_cells psegs m0 pv (zs_st S) -> rw_cells psegs m0 S (di_s5 body pv 42 wr wb9 ml W P H B) ->
            ro_cells psegs m0 AddrP.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrP.d_z_errmsg)] ->
            ro_cells psegs m0 (addr! (AddrP.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)] ->
            munch [(S, S + 5968); (pv + 48, pv + 56)] m m0 -> wmono psegs m m0 ->
            evt psegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0
                     a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr)
                     (Z_to_bv 64 w) (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x2e4))) fc None m0 (seg_rom psegs))).
  { intros mq a0 a1q a2q a3q NUL MIq STq FRq ZSq DSq GOTq ZEq MUq WMq.
    eapply (init2_fail Q mq F fc ra sp gp tp t0 t1 t2 a0 a1q a2q a3q a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6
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
  r30_cut DS.   (*      the 23 steps below store into the state *)
  (* sym_buf, level, strategy, sym_end, method ; mv a0,s0 ; the ten loads (1.4: s8 too) ; addi sp ; j deflateReset *)
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. zstep.
  r30_join DS.
  rewrite symend_val in *.
  release_frame FR ST (bv_unsigned sp).
  eapply KO; try eassumption.
Qed.

(** after deflateEnd returned (+ 0x2f0): Z_MEM_ERROR through the epilogue *)
Lemma init2_seg6 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo : Z) (fs8 : word),
  stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  evt psegs (fun ms' => ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7
                                        fs2 fs3 fs4 fs5 fs6 fs7 fs8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc fra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateInit2_ + 0x304))) fc None m (seg_rom psegs)).
Proof.
  intros until fs8. intros ST LOSP FR.
  (* li a0,-4 *)
  zstep.
  exact (init2_ret m F fc fra sp gp tp t0 t1 t2 fs0 fs1 _ a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 fs8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 s6 s7 lo s8 ST LOSP FR).
Qed.
