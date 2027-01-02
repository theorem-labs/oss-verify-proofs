(* ZIB_P, LEN's fast path, the arm (g-residue,        's offer B       ): the P twin of                 (          ).
   One back_step at LEN with have >= 6 and left >= 258, from LEN's entry (pcb_arm LEN = +0x8ec) to the dispatch, over
   IBMEM / IBFIX / IBVARS: LEN's stores (IbA_LenFast2p), inflate_fast by        's IfBkSpecp contract at infback.c's
   fixed tables on the filled state and the unread input (IbA_LenFast3p), the reload (IbA_LenFast2p), IBMEM after
   (IbA_LenFast4p), the model (       's IbA_LenFast1p, IbFastShift).  lf_facts lists what the loop invariant must give
   LEN here.  On P inflate_fast's frame is 112 bytes, strm stays in s1 (IBFIX's), and its messages are infback.c's own
   strings (the linker merged them: msg6p_addr = ib_msg_addr on inflate_fast's three). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InffastCtx IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p IfSpec6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require If6_runp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IbFastShift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IfwSpecp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IfBkRunp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IfBkSpecp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbRomL6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenFast1p IbA_LenFast2p IbA_LenFast3p IbA_LenFast4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_LenFastp () := KReplay.lz_vm "#$QbC:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b4J6BP7IbCtx6p4ibstI47Corelib7Numbers7BinNums1Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!sp=N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!up,4Init9Datatypes6option00I!w+g5IBMEM00C!ssjFIX!sqh6IBVARS!srV8ZlibSpec6zmodel7InfBack3b_wC9!suT7DslSpec8ZArmsGen7ib_instI!srf8ib_outst!x^45Logic2eq!waX!uz3<InflateState7is_mode!s~s3w_s!sztLENC56Stdlib6ZArith6BinInt1Z2le!~4>Z02!vXur_hav!vXwr!tzwleftI<!}D^<IbA_LenFastp3FXG3Arm8lf_facts!#3<jbx_sp!{f83and00!xo<3add!tQh8IB_FRAME!uGjc_sp!zu>t!uH=pow!sC<6modulo!{Z@1!#3N9x00I8!uRT6CatSim6mstep!x^^2DP5DPImg5psegsC!tXU8PropExec4mkst!#7nU2E1:SymEx2Expr2zw!xYh7pcb_arm!ss[3D6P6Segs6p7s6p_rom!v;`getrK!#?CC!#@X,!y;-4True01!v6`=!#37,2p4lf_A!|alZP!#5zr8is_wsize!#BK;4bool00!z-Y9!z-%Tac6reg_inK!t5<list!#Dj-!sF81K!tuA2!tuY6MemRel9!s7$_out!xpl3!xp$FC!#8%7notK!#FbB!uHa4cell!t2<3na!w9?!sE$1!#=+vnext!{{h4bc_W!tps6ir_pu!tomS!vawhold!s~wbits!#3kw!#DdY!|e91!|e$s!#6Wix!#6WX!x\7x!x\X!sp9W!#9-kWN!sqh6bx_IN!vIi6bc!srr!uZmNI!srkc!srl5bc_!uYj7bx_d_ZS!#GN8or!#LCi!t5%fZ!#I`<sub!t8o!}0\3J6P9InflRod6p;rod6p_clea!#QIus_la!#I4Z!#=k%5cell!#7Kf6ZIface7arr_get!ucs9is_window!t$s8ic_in!#=:X!#W,Bc!}elCP!wjnzlengthC!#C3;sndI!#Gc@!#_,f!#b%,i!tZ=f!{HX!#aR39ibo_total!u0qo!tklcalls!stg;ibo_stopped!svg5ibo_h!z>m;arr_of_lis!#G?h;ib_msg_add!#6ds6ic_msg!tvh:ib_codept!tut:is_lenc!#hWu;is_dist!t&w!u,&!#JGv!u,'bitsI!t&r7!x4&00K!t${!#S2s8is!z;$!#LWh7ibframe!#?c_6mappe!#hBh6ibarr!#O+jc_R0!#<_marr_len!xAww!#XNY!zDAis_saneI!#c_<!v=n8MSG_NULL!x'`8IfBkRunp8ff_ok_bk!zZV3J6B;IbFastShift8ib_norm!#CO`!#Vl4!svsr!#cRA1!#MO;>pow_pos_nonneg!sN<:pow!sJ'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&!#j>72eq!#pm3!u,,:comparison!#t`=7!sL%eI!t`5:ZM!s1';!s\%!w+$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKi!#HQ>uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op2!spG!#kb=!ur$1!t8I5!t8E7!wK<8B!uq&C!yt@CZ!sT$Checker_sound!sXA=!sX0C!z0<4findK!sq@!{A0!wEE5Psatz06!sOK2!tLN1!|g@3!sD@!ziG5!xaI3!xaE3!t<F3!#3z;=pow_le_mono_!x+,!sM&:!s,%_dec;Z_lt_le_dec!~%26Specif7sum!#uh%!#8]j2p8lf_pre_b!v#E4!tEn7lf_mem1C!#{u?4BvWf!#8]9x!#|793and01!#E?_@!s7$_out_wbyte!$%iV7CatExec6!sh&!$@{9?!s<26BvBase=Z_to_le_!sc%!uC_>!uC,refl!#x]78eq_ind_rI!#w7?!#<H<6of_nat!#Z5;6!#\1%!vf]D!sh%_!v71!uC76!uC%!#6#5;ZifyClasses7rew_iff!sMB9and_morph!vW9iff!vu&!sm@5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!#51E6!#IL75False!$&zZ!zY&:in_frang!{Ib;sub!so+!yyVStoreOk<!}a%_grow!t_a@cell_write_other!st`?!st-sameC;!#7,]!$>S3<lf_!#{j%_b!#9Oua!t}}a".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** The model: what inflate_fast_bk leaves of the state, and the modes it can set *)
Lemma inflate_fast_bk_keep : forall s c r,
  w_r (inflate_fast_bk (mkW s c r)) = r
  /\ is_last (w_s (inflate_fast_bk (mkW s c r))) = is_last s /\ is_wsize (w_s (inflate_fast_bk (mkW s c r))) = is_wsize s
  /\ is_whave (w_s (inflate_fast_bk (mkW s c r))) = is_whave s /\ is_wnext (w_s (inflate_fast_bk (mkW s c r))) = is_wnext s
  /\ is_window (w_s (inflate_fast_bk (mkW s c r))) = is_window s
  /\ is_lencode (w_s (inflate_fast_bk (mkW s c r))) = is_lencode s
  /\ is_distcode (w_s (inflate_fast_bk (mkW s c r))) = is_distcode s
  /\ is_lenbits (w_s (inflate_fast_bk (mkW s c r))) = is_lenbits s
  /\ is_distbits (w_s (inflate_fast_bk (mkW s c r))) = is_distbits s
  /\ is_codes (w_s (inflate_fast_bk (mkW s c r))) = is_codes s /\ is_lens (w_s (inflate_fast_bk (mkW s c r))) = is_lens s
  /\ is_work (w_s (inflate_fast_bk (mkW s c r))) = is_work s /\ is_sane (w_s (inflate_fast_bk (mkW s c r))) = is_sane s
  /\ ic_input (w_c (inflate_fast_bk (mkW s c r))) = ic_input c.
Proof. intros s c r. rewrite inflate_fast_bk_eq. destruct (ff_loop_bk s c r) as [f [[md [g|]]|]]; repeat split; reflexivity. Qed.

Local Ltac mode_fin :=
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  let H := fresh "H" in intros H;
  first [ discriminate H | injection H as _ <- _; first [left; reflexivity | right; reflexivity] ].

Lemma dodist_bk_mode : forall k x s here f f' md g, dodist_bk k x s here f = FBreak f' md g -> md = TYPE \/ md = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' md g H; [discriminate H|].
  rewrite dodist_bk_S in H. revert H. unfold dd_step, dd_len, dd_far. cbv beta zeta.
  destruct (negb (Z.land (code_op here) 16 =? 0)); [|destruct (Z.land (code_op here) 64 =? 0); [apply IH|]];
    mode_fin.
Qed.
Lemma dolen_bk_mode : forall k x s here f f' md g, dolen_bk k x s here f = FBreak f' md g -> md = TYPE \/ md = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' md g H; [discriminate H|].
  rewrite dolen_bk_S in H. revert H. unfold dl_step. cbv beta zeta.
  destruct (code_op here =? 0); [mode_fin|].
  destruct (negb (Z.land (code_op here) 16 =? 0)); [unfold dl_len; cbv beta zeta; apply dodist_bk_mode|].
  destruct (Z.land (code_op here) 64 =? 0); [apply IH | mode_fin].
Qed.
Lemma inflate_fast_bk_mode : forall s c r,
  is_mode (w_s (inflate_fast_bk (mkW s c r))) = is_mode s \/ is_mode (w_s (inflate_fast_bk (mkW s c r))) = TYPE
  \/ is_mode (w_s (inflate_fast_bk (mkW s c r))) = BAD.
Proof.
  intros s c r. rewrite inflate_fast_bk_eq.
  assert (HL : forall f md g, ff_loop_bk s c r = (f, Some (md, g)) -> md = TYPE \/ md = BAD).
  { unfold ff_loop_bk. apply (iterZ_res_inv (fun res => forall f md g, res = (f, Some (md, g)) -> md = TYPE \/ md = BAD)).
    - intros a f md g E. discriminate E.
    - intros a b E f md g Eb. subst b.
      destruct (fast_trip_bk _ s a) as [f'|f' md' g'] eqn:Ef.
      + destruct (_ && _); discriminate E.
      + injection E as <- <- <-. unfold fast_trip_bk in Ef. cbv zeta in Ef. exact (dolen_bk_mode _ _ _ _ _ _ _ _ Ef). }
  destruct (ff_loop_bk s c r) as [f [[md [g|]]|]] eqn:EL; cbv beta iota zeta delta [If6_runp.ff_post];
    cbn [w_s is_mode iset_mode iset_bits iset_hold].
  - right. exact (HL _ _ _ eq_refl).
  - right. exact (HL _ _ _ eq_refl).
  - left. reflexivity.
Qed.

Lemma lf_msg_addr : forall m, m = MSG_NULL \/ fast_msg m -> msg6p_addr m = ib_msg_addr m.
Proof. intros m H. unfold fast_msg in H. destruct H as [E|[E|[E|E]]]; subst m; reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* zlib 1.4 (                 , STATEMENT EDIT of lf_s_whave_b): back_fast no longer updates whave before
   inflate_fast (the lead's lf_s; the 1.4 code at inflateBack + 0x8a4 .. + 0x8d8 has no whave store), so lf_s keeps
   whave either way *)
Lemma lf_s_whave_a : forall w, is_wsize (w_s w) <= is_whave (w_s w) -> is_whave (lf_s w) = is_whave (w_s w).
Proof. intros w _. reflexivity. Qed.
Lemma lf_s_whave_b : forall w, is_whave (w_s w) < is_wsize (w_s w) -> is_whave (lf_s w) = is_whave (w_s w).
Proof. intros w _. reflexivity. Qed.

(* a cell through stores elsewhere, or the last store's own *)
Local Ltac cw :=
  first [ assumption
        | apply cell_write_same; [lia | lia]
        | apply cell_write_other; [cw | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                  | rewrite length_Z_to_le_bytes; lia] ].
(* agree_out through stores inside F *)
Local Ltac aw :=
  first [ apply agree_out_refl
        | apply agree_out_wbytes; [aw | lia | rewrite length_Z_to_le_bytes; lia
                                  | intros ?x ?Hx; rewrite length_Z_to_le_bytes in Hx; cbn [in_franges lf_F]; lia] ].

Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Notation FR := (bc_sp v - IB_FRAME).

  (** what the loop invariant must give LEN's fast path *)
  Record lf_facts (b : ibst) : Prop := LFF {
    lf_in_len : arr_len (ic_input (w_c (b_w b))) = ir_next (w_r (b_w b)) + ir_have (w_r (b_w b));
    lf_next : 0 <= ir_next (w_r (b_w b));
    lf_in_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
              0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256;
    lf_win_len : arr_len (is_window (w_s (b_w b))) = bc_WN v;
    lf_win_b : forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256;
    lf_put : 0 <= ir_put (w_r (b_w b));
    lf_put_left : ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b));
    lf_wsize : is_wsize (w_s (b_w b)) <= bc_WN v;
    lf_hold : 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b));
    lf_bits : 0 <= ir_bits (w_r (b_w b)) < 64;
    lf_whave : 0 <= is_whave (w_s (b_w b)) < 2 ^ 31;
    lf_wnext : 0 <= is_wnext (w_s (b_w b)) < 2 ^ 31;
    lf_lb : 0 <= is_lenbits (w_s (b_w b)) <= 15 /\ 0 <= is_distbits (w_s (b_w b)) <= 15;
    lf_sane : 0 <= is_sane (w_s (b_w b)) < 2 ^ 31;
    lf_lc : match is_lencode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lf_dc : match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lf_msg : ic_msg (w_c (b_w b)) = MSG_NULL;
    lf_ffok : ff_ok_bk (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) = true }.

  (** ** LEN's stores, either way whave goes *)
  Lemma lf_pre_any : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) -> lf_facts b ->
    exists R1 M1, msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R1 (zw AddrP.f_inflate_fast) M1 s6p_rom)
      /\ getr R1 1 = zw lf_A /\ getr R1 10 = zw (bc_ZP v)
      /\ getr R1 11 = zw (is_wsize (w_s (b_w b)))
      /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R1 q = getr R q)
      /\ agree_out (lf_F v) M M1 /\ (forall x : word, M x <> None -> M1 x <> None)
      /\ cell DPImg.psegs M1 (bc_ZP v) 8 (I0 + ir_next (w_r (b_w b)))
      /\ cell DPImg.psegs M1 (bc_ZP v + 8) 4 (ir_have (w_r (b_w b)))
      /\ cell DPImg.psegs M1 (bc_ZP v + 24) 8 (bc_W v + ir_put (w_r (b_w b)))
      /\ cell DPImg.psegs M1 (bc_ZP v + 32) 4 (ir_left (w_r (b_w b)))
      /\ cell DPImg.psegs M1 (bc_S v + 96) 8 (ir_hold (w_r (b_w b)))
      /\ cell DPImg.psegs M1 (bc_S v + 104) 4 (ir_bits (w_r (b_w b)))
      /\ cell DPImg.psegs M1 (bc_S v + 76) 4 (is_whave (lf_s (b_w b))) /\ 0 <= is_whave (lf_s (b_w b)) < 2 ^ 31.
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbA_LenFastp ()) [] "#2;1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000g001:S1!s-$Xg002DS11g002bS12g003GS13g003lS14O1O1S15O1S16g004QS17Q11Q13!s%4!sR&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O2S1?Q1>g0054Q!ss&9!sa%@O1S1ApB1000S1Bg005VS1Cp,1vf3f2f0O4g006c!s7$2O2g007np,1vg009:S1Dg00:IS1Eg00;US1Ff5O3f3O3g00<dS1GQ!ul$=>S1Hg00>VS1IQ1DQ1EQ1Ff6O3O1O1g00?jS1J!s\$A>S1Kg00AZS1L!u\$2!u_+MO1S1Ng00B8S1Og00CPS1P!sv,7!sv%O2Q1KQ!sd,<!s;$1S1Qg00DdS1RQ!s\/8!s\'g00F<S1Sf9!tb$GYp,1vp,1C!sA$HdS1TQ!tj$I?S1UQ1U!t2'!s%D2!s+'2Q!u;%VO1S1W!tf%!s$;S!yB$I\S1YO2!t9:!xU$ZO1S1[!s_/\!u$$JjS1]p,1vO1O2S1^Q1Tg00L5S1_Q!s?'g00LQS1`!t-'!w0&a!s6$2!s%1!sB&bO1S1cO1S1dO1S1eO1S1fO2S1gO2S1hQ1TQ!xf'LnS1i!t:+!sz$!za$jO2S1kg00MNS1lO3S1m!wy$!sO+`Q!tQ3!{w$nO1S1o!tU%pO2S1qO2S1rO2S1sO2S1tO2!tM$^Q1tg00MlS1uQ1?!s%$uQ1B!s%$Tg00NFS!{&$OIS1wg00PPS1xp,2fxf<g00QQS1yg00RUQ1J!t=%zf;g00SbS1{O5Q!sS'1Q1y!wa1!vR2!xn/!sD+!}g$|O1S1}!t'%~O!xt=20f0Q1{O5S21O3!v|'>g00TmS22f1g00UnS23Q16!tY$4!xD$VQS24O3S25O2Q!uC$VmS26O1O3S27!sm+Q22f1Q!sc,3!w0%28O1S29Q!si%:!si'X=S2;!yh&1S2<O3S2=!sr<nO1S2>!sj&?O2S2@!sm%YHS2AQ!~h/>O3S2B!uj&!u[%7Q16O1S2CQ1Gg00ZaS2Dg00[AS2Ef0g00\HS2FQ2CQ25Q!s/&:!s/'?!s/'!uO/MO1S2GO1S2H!tc$g00\hS2IQ2CO1S2JO3!s$&2g00]HS2KO3S2L!uS,3f1O2S2MQ22f>!s2%NO3!#6<$i201qpB1120!yy%]hS2Og00^oS2P!vR%f;f0!uT&>g00`?S2Q!t+$Af<f0!w}$`XS2RQ1@O1S2SO3O1Q!sI+2f1O1Q!s<%S2T!tE'11x!tE$1!tE%a:S2UQ1wf0Q!wq'g00b<S2VQ!s%7g00b[S2W!x@%XO1S2YO1S2ZO1S2[O1S2\O1S2]O1S2^Q1Uf=g00c:S2_Q1PQ2BO1S2`O1O2O5Q1TQ!tJ'1U!tM+!wE$9O1S2aO2S2bQ2ZQ1OQ!s\$!sZ@3Q!wt%cO1S2dO2S2eQ!tR$g00dRS2f!uU+e\S2gQ!tVG;O1S2hO2S2i!tV$R!tV8g00g3S2j!t[013Q!tY%k!vJ%lO2S2mQ2^g00h=S2n!uI:!sl413Q1VO1S2o!~A'pO2S2qQ2Zg00iUS2r!sqF~O1S2sO2S2t!s_%jmS2ug00lFS2v!w`$O1S2w!sl%1KQ1lQ2wO2Q1_Q2w!#6a,dO1S2xO2S2yO2!s$Ai222M1pB012!s4$32R!s4%3O2f0!#6v$!t<$hQ1sQ!#6z6Q1vQ1w!#6>'@Q1zf?Q1{O5Q!#55&!#4L$!#3^/@Q1yQ!#391BO3S2z!#39-2CQ!}d,!}[$B!}[%{!}['!}V+Q2OQ!}L+?!}L,!||,@f0!||+Q!||'!|w+Q!|r3!zW%fAQ!{~&zO1S2|!zN5!{e,|!xO3!{D'Q!{?'Q2gQ!sj8!zy+!sj5mQ2^Q2n!sA7qQ2ZQ2r!sA7t!sA$uQ2v!u0$O1S2}!yN0}!yN&}Q!y;E!y5'!y//!x~%TQ1mQ1r!y/GDQ1zfC!y/XFO3S2~!y/AFf1O2!y+AC!y+7D!y+XE!y+'~O1S30!y+>!sC$!y+E!sj8!y+'!sj6!y+'!sA6!y+'!sA6!y+/!vn$S31!y+/31!y+%31!y+ZmQ1rg00mVp!#H7'!t+$_!z2$!#?O&2S3!s=+!#8p3!s%,bO1S33O1S34O1S35O1S36O1S37O2S38Q1gO2S39!#Er$Q1i!wk-aO2S3:Q1lO3S3;O2S3<!tX%32Q3<!zmGIQ1zfH!zmXKO3S3=!zmAK!zmEH!zm7I!zmXJ!zm&3=O1S3>!zm?>!zmI>!zm?>!zm=>!zm=>!zm?!vn%S3?!zm0?!zm&?!zmY!x{&TQ39Q3;!y+GMQ1zfL!y+XOO3S3@!y+AO!y+EL!y+7M!y+XN!y+'@O1S3A!y+?A!y+IA!y+?A!y+=A!y+=A!y+@!vn$S3B!y+0B!y+&B!y+Z9Q3;g00na!#4s7j!#4s+CQ!#4s+!#DB7!#P4&36O!#Oi03DO2S3E!#4q%F!#4q,!sn+jO2S3G!#4q%HO2S3I!#4q%CQ3I!zkGRQ1zfQ!zkXTO3S3J!zkAT!zkEQ!zk7R!zkXS!zk'JO1S3K!zk?K!zkIK!zk?K!zk=K!zk=K!zk@!#Vv$3L!zk0L!zk&L!zkZ!x{%TQ3FQ3H!y+GVQ1zfU!y+XXO3S3M!y+AX!y+EU!y+7V!y+XW!y+'MO1S3N!y+?N!y+IN!y+?N!y+=N!y+=N!y+@!vn$S3O!y+0O!y+&O!y+ZFQ3Hg00ok!#4q7f!#4q+PQ!#4q+!#T+'115S3Q!sK'!#4S%R!sg,!sB,S3S!tv$!s7&!t|&S3TO2S3U!#4^%PQ3U!zXG[Q1zfZ!zXX]O3S3V!zXA]!zXEZ!zX7[!zXX\!zX'VO1S3W!zX?W!zXIW!zX?W!zX=W!zX=W!zX@!vn$S3X!zX0X!zX&X!zXZ!x{%TQ3RQ3T!y+G_Q1zf^!y+XaO3S3Y!y+Aa!y+E^!y+7_!y+X`!y+'YO1S3Z!y+?Z!y+IZ!y+?Z!y+=Z!y+=Z!y+@!vn$S3[!y+0[!y+&[!y+ZRQ3Tg012@!#4^5g013LS3\!#3z+]!sB'UQ!s='g014XS3^!sK,_!#4f%`!tu-!sE-a!t~$^!#4f1bO2S3c!#4f%]Q3c!z`GdQ1zfc!z`XfO3S3d!z`Af!z`Ec!z`7d!z`Xe!z`'dO1S3e!z`?e!z`Ie!z`?e!z`=e!z`=e!z`@!vn$S3f!z`0f!z`&f!z`Z!x{%TQ3`Q3b!y+GhQ1zfg!y+XjO3S3g!y+Aj!y+Eg!y+7h!y+Xi!y+'gO1S3h!y+?h!y+Ih!y+?h!y+=h!y+=h!y+@!vn$S3i!y+0i!y+&i!y+Z`Q3bg015d!#4f1K!#4f$70S3!#P>,kQ!#4f+j!#4f'8<S3l!sK,m!#4f%n!sS$!tx+!sH-o!u%$l!#4i1p!#B{&!sP+!s7'!tP+!x[%S3qO2S3rO2S3s!#5A%kQ3!#lLGmQ1zfl!{;XoO3S3t!{;Ao!{;El!{;7m!{;Xn!{;'tO1S3u!{;?u!{;Iu!{;?u!{;=u!{;=u!{;@!vn$S3v!{;0v!{;&v!{;Z!x{%TQ3nQ3!#lIGqQ1zfp!y+XsO3S3w!y+As!y+Ep!y+7q!y+Xr!y+'wO1S3x!y+?x!y+Ix!y+?x!y+=x!y+=x!y+@!vn$S3y!y+0y!y+&y!y+Z!x{%TQ3pQ3q!y+GuQ1zft!y+XwO3S3!#xXAw!y+Et!y+7u!y+Xv!y+'zO1S3{!y+?{!y+I{!y+?{!y+={!y+={!y+@!#xU$3|!y+0|!y+&|!y+ZpQ3qg019Gp!$;`,1:TS3}Q1KQ38!#d_,!s7$E!#re,!sR%n!sa,Q!s\'g01<;S3~Q3~!$8R,YO2S40Q1\O2S4!$=k&!sD'!s}2<X!s}5EQ!s\5!tl+O2fwQ!$@w%{fzfxO4!s5'|f{fy!{YG}Q1zf|!{YWp+01@O3S42!{\@!sM$!{_E|!{_7}!{_X~!{_&42O1S43!{_>!sC$!{_E!sj8!{_'!sj6!{_'!sA6!{_'!sA6!{_-!vq%S44!{_/44!{_%44!{_Xg01=ep+01OO1!tC%p+01P!#lx/2aO2!uM$H!xW3!wI$!u%$!sa+Q!sa1H!sa$g01?7!sc3T!sc5R!#n@<|O1S45O1S4!#nA$!t`$!z95U!s{5S!vc,!sS2V!sS5T!tP=nO1S47!{<&2!x;$!#b^&5g01@OS48!sl&!y?-!$@E%Q2VQ2WO1!#b@'g01ARS49Q10g01BdS4:!tm3X!tm&2O7Q!t%+VQ1U!sC$!{5&!sW/YO3O1S4;!#4R$!tG21OQ4;O1Q10Q!tD'D>S4<g01EWS4=!sp0ZO3S4>O1O1!v-$!|G%!s6$S4?f0O2O3i241j!y_$4O7!v_,WQ1UQ40!tM$ZO1S4@!vJ%!u+%YQ4?!|B'!z~%1O!u<3[!u<%AO1S4B!#5J%G!u,$BQ1lO3!s7$!se$!#J/&!t'&ZQ2_Q4AO1O2S4C!#5v%UQ4CQ4BO2S4DQ3mO2!#LG'!#Yh&Q!sR'4DQ3_!|;,!}=+!u/$g01FkS4E!#3Z+!#Zg'5!sP1!tB$E!|J1g01H6S4F!w>%IHS4GQ2Dg01IeS4HQ10!y#$JES4I!v#,\O3S4JO3!#3k/!t16!|r%Q2D!t+%KTS4KQ2DQ!t#&Q4JO3!x}+1ln010!s#$20000!t%@1j!x'$g01L1g01M?!tk2L!utCd!sf'NNQ!sTEh!vJ'O\!sT'!tg;!$@E'8O1S4M!}J+g01Pl!sc&!#5P-Q1G!v1$!v71!w3-]O3O3Q2K!#9e%!z/%F!s+$G!sZ;^O3O3S4NO2!#_x+3!}a,[!yy,!~d4!#`>&!}A'R6Q4!#qh$7!#R=&!vH0[!}>$!$3#,2kO1S4O!uk'SLg01T]S4PQ!~%2^!#3L%!vl0!su435!#5''!#?/&5!vT%10!#8G5_!s{%Q1J!#=v%!t#']!#6><cO1S4Q!#3J$R!wu,V4S4Sp,1vg01WDS4T!t:3`!~n%U!#<\1!t<5!#3q&!su+X_S4VQ!s`F!$$z29O1S4!$Wj+!zT&Z;S4X!su%!ssI2Q!sk5[VS4Y!sk+0Q1Gg01]2S4ZQ!uq5a!w,%g01^Lf0!yt1!$'4C2Q12!|-&!$Y8,!tZ&1L!$TZ$4\Q2Z!u%0!u2,7!s\1S4]!zm+_f!ty3b!#:K+!z}%i251opB112!}?+!s?%g01a?p,1v!},%2g01bLS4^!zk$Q40Q1YO3Q!s6%_!zc,37!s<+`!un,3D!s<+a!#<c+!#w~'!sB'b!#3A+4OO3g01cPp,1v!u<3fO3O1p+01c!~f&!#:B9g!zR%_O1S4`!#:B/`!#:B@fQ2_Q4_!#:B$a!#:B+aQ4`O2S4b!#:B:!sR&4b!#:B,!#I@Ep+01hQ1z!u'$!#IFZjO3S4c!xv&!#IF<!#fHD!tT$!#II5!tt$!#ILVp+01!#fQ&4cO1S4d!vy%eO!#IR9dO1S4fO!#IUEdO!#IU=dO!#IU;!sA5!#IU'!sA5!#IU-!w$$S4g!#AU-4g!#IU%g!#IUV;!{#<i!}e'!zy-f!zy;4e!zg,eQ4fO2S4h!zg;!sR&4h!zg0!yy+2!wy&!$]T$a!$_%$4iO2Q1yQ40O1S4j!#<r+!sW4LQ1}O1!s\&k!s\%!#:P'1S4l!sbAo!sb+m!sb%1!$H91!#6<-!s+$!$:P&S4n!#5e0!s;%o!t>AW!t>+pO2Q2<!sT=2d!sO&q!tg&!#8'9!#7r,2O1S4r!tOA|!tO+s!ug9!u^'!uU9t!t+A!$jX&!t1&uO2Q22g01d\S4v!y#'uO2S4wO3!sl84\!sb&x!sb$Q!s],xO2S4yO3!{G/!#5GIl!#5G%k!#5GZnO3S4!#`E@!sM$!#5GGk!#5G9l!#5GZm!#5G&zO1S4!#`Q>4!#`QH4!#`Q>4!#`Q<4!#`Q<4!#`Q?!vz%S4!#`Q/4!#`Q%4!#`QVp+01f!yx0kQ4iO2Q!#3T6lQ4kO2Q!#336lQ!~x$!~67lQ!}{<lQ!}m$!}C7lQ!}0$!|X7l!|&$Q!|&4l!{c$Q!{c5!se1m!u<=m!u<=m!u<=m!u<=m!u<=m!u<:m!u<7!}wI20!}w&o!}wZ22O3S4}!}wC22!}wHo!}w920!}wZ21!}w'}O1S4~!}w?~!}wI~!}w?~!}w=~!}w=~!}w@!$x+$50!}w/50!}w%50!#kJX!yT/o!{C<20!{C<20!{C<20!{C<20!{C<20!{C920!{C9!sc11!tw=1!tw=1!tw=1!tw=1!tw:1!tw5!}:J4!}:%23!}:[6O3S51!}:D6!}:G23!}::4!}:[5!}:&5!{-$2!}:>!sC$!}:E!sj8!}:'!sj6!}:'!sA6!}:'!sA6!}:-!vz%S53!}:03!}:&3!}:d23!z~=4!z~=4!z~=4!z~=4!z~:4!z~7!sa15!tZ=5!tZ=5!tZ=5!tZ:5!tZ3!|XJ8!|X&7!|X[:O3S54!|XD:!|XH7!|X:8!|X[9!|X'4O1S55!|X?5!|XI5!|X?5!|X=5!|X=5!|X@!%7e$56!|X06!|X&6!|Xe7!za=8!za=8!za=8!za:8!za5!s_19!t==9!t==9!t=:9!t=1!{vJ<!{v&;!{v[>O3S57!{vD>!{vH;!{v:<!{v[=!{v'7O1S58!{v?8!{vI8!{v?8!{v=8!{v=8!{v@!vz$S59!{v09!{v&9!{ve;!zD=<!zD=<!zD:<!zD3!s]1=!sx==!sx:=!sx/!{<J@!{<&?!{<[BO3S5:!{<DB!{<H?!{<:@!{<[!%1u&5:O1S5;!{<?;!{<I;!{<?;!{<=;!{<=;!{<@!vz$S5<!{<0<!{<&<!{<e?!z#=@!z#:@!z#1!s[1A!s[:A!s[,!zZJD!zZ&C!zZ[FO3S5=!zZDF!zZHC!zZ:D!zZ[!%3K&5=O1S5!%'\>5!%'\H5!%'\>5!%'\<5!%'\<5!%'\?!vz%S5!%'\/5!%'\%5?!zZeC!yb:D!yb/!z=1E!#fg+45O!#fb%5@O!#k:$n!#mh12GO3O1S5A!y9,!ss;7!ss+B!ss&rQ!s^G[!s^+C!s^%1O!s^G2!#lc'5DO!#jz'!x\/!%'4$1!v92!tI/M!si+E!si&R!tI+!wF%!}@JH!}@&G!}@[JO3S5F!}@DJ!}@HG!}@:H!}@[I!}@'FO1S5G!}@?GO1S5H!}CG!sm$S5I!}F;!sp$J!}I;G!}I=!s_$K!}L>!w-$S5!%$7/5!%$7%5L!#huX2A!y|0GQ!|a=I!#wK%!{F6HQ!|K'5K!sF:!|3&5H!sF:!{s&5I!{`4HQ!{M'5J!{H/!si1IQ!}v-!u02K!~k%M!u39IQ!}x/!sK=!}e:M!}e8IQ!}R/M!}R,!}PJL!}P&K!}P[NO3S5N!}PDN!}PHK!}P:L!}P[M!}P'NO1S5O!}P?OO1S5P!}PG!sm$S5Q!}P;!sp$R!}P;O!}P=O!#;s?!w'$S5S!}M0S!}M&S!#;sdK!{@>M!}J=L!}&,P!sF:!}&'Q!z}4L!}&,R!zx,!sg1M!|F/!tf2O!}$%T!ti9M!|[<T!|[8M!|[0!s{&!|YLP!|Y&O!|Y[RO3S5U!|YDR!|YHO!|Y:P!|Y[Q!|Y'UO1S5V!|Y?V!#EEH!sj$S5W!|V;VO1S5X!|V;V!|V=V!|V@!w$$S5Y!|V0Y!|V&Y!|VeO!zn>Q!|V=P!|6,W!zX4P!|6,X!zS'!se1Q!{R;!tP2!xg$S5Z!{g8Q!{g0Z!tw'!{eHT!{e&S!{e[VO3S5[!{eDV!{eHS!{e:T!{e[!$T~&5[O1S5\!{e?\!{eI\!#N+>\O1S5]!{b;\!{b=\!{b@!v}$S5^!{b0^!{b&^!{beS!zDJ!$\_&!zA5T!{P,]!sC%Sp+02W!zDJX!zD&W!zD[ZO3S5_!zDDZ!zDHW!zD:X!zD[Y!zD'_O1S5`!zD?`!zDI`!zD?`!#UJ<`!zA=`!zA@!vz$S5a!zA0a!zA&a!#J|YM!vz$0g01egS5bQ10Q4<!$U&12iO3S5!$H_$2!u~$!vi%cO1S5dO1!vT$!$F=$3!tf&!$ac32j!zw'Q10!u6+f0O2S5eQ1_f0!#8C5lO3S5f!{V&!%+O+!$O}$!tv6mO3S5gO!$a}/!s6%!z3%S5h!vM&hQ1LQ1[O1S5i!v9%!y_+4!v0%Q!v'&:Q1IQ!tS'!$OP-!u=%!u3'!%Hi+!tw6!$eA22oO3S5jO1S5k!tj$3S5l!th&lQ!t`/i261i!te$6!vx'!~q4n!vx,!$Y5$U!sK&!t0%mO1!zQ$m!sI$2AQ5k!u6%K!}{530!sr%!uE-!uC,!#Q#331!#;Y$nO1S5o!u6&o!%uf%2rQ5n!v-%!sk0!#GH232!tA%S5p!sh&p!wb$<O1S5q!sc2!$jq233!sc'r!sc&r!{n&!s[+g01g9!s]34!s]'s!s]&s!s]/!x++X!s^35!ug%tO1S5uO2Q1KQ5u!t}$!{r$v!xl2YQ!sQ%w!sQ&wQ!sI%!tm1hR!t53!&74%S5x!tm&x!tm'4Zp-0!$ZX43!&6n%!zP'Kf0Q4]O2O2S5yg01ijS5zQ5zi273ofsn011210003101270000!t$'V!t$3!&7:%Q5yQ!si$!sb7!z6%!$aB339O!$\>&jF!#:L$2Dg01kYQ2v!sO0:O3S5{!sP$lhg01n4Q5{!sa&oD!s2%3g020TS5|!$PB%!{R%!#3:23;!wi%}O1S5~!$Xk?3:Q2_Q5}O1O2S60O!$Q&&60Q5~O2S61!$Q&9!sR'61!$Q&'Q1_!tZ6<!tZ$62O1S6!$0/$p+01!#Zo$0Q63!%bC$64g0214S65Q1aQ1fO2S66!sw$lQ1aO2S67!yg&1!%B'%1lQ1g!#3%&S68!s/'9!sN'!s\$:Q5zg021\S6;!t$%f1O3pB0000i282HapB0128S6<Q!sS$!sd'g!#5f/8S6=Q!tj&pO2S6>Q!t_,p!t_,q!t_,?!s/'@!t#&!tO&p!tO,!tI'A!tI1q!tI3B!tI&2xO2S6C!tI,2x!tI+!vw$!t@&D!s/'E!tI02x!tI5F!tI0!sk,!tI'Gg022@S6H!#?5,!vw$I!sY';!#5{+!s7%!$_H&lQ3:!su-!t_$J!u@'!#5X3D!#7g&S6K!uW-!sN4EO3S6LO1S6MO1S6N!wB,`!t#9FO3S6OO1S6PO1S6Q!#;0/!tc$R!vD1!sh4G!#48%6S!v^5T!x%1!tR$6SO2S6U!vi3VQ6H!%k%16W!u^'j!vd2!sE%X!vg'G!u&3YQ6H!%-[,!sT$Z!sb'!&BD'Q!sh+1k!sh3[f3g0231S6\g023Kg0241Q!|G&O2Q67eS6]O1S6^!wS<H!~:%_O1S6`!wPDIO3S6aO1S6bO1S6cO2S6d!zt,ef7Q!t?%fQ6Df:!s3&gQ6?f=!s3&hQ68Q10Q2Ig024RS6iO1Q4HQ6iO1g025>S6jQ10f!y^$kg025\S6l!$x:%26:S6mg026^S6n!s;'7IS6og027hS6pQ6pg028HS6qg028hS6rQ!sQ&Q6oQ!sG$Q!sB$9LS6sQ10g02:7S6tQ10Q14O2S6ug02:ZS6vg02;AS6w!sA$lO2S6xO4g02;dS6yO7Q2RQ6pO1Q!t29Q!t,$Q!su$<DS6zg02<kS6{!s<$!s{%!}@$|Q11Q1dO1O3S6}O4Q6yO7S6~O8g02=N!t&,qO2S70g02>0f0f2Q6\Q2DQ5|O!$wP%g02>bf0f2O2Q5|O3dg02?N!u4%f1O3O4S71i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!&7=$<!sr$GQ10f!v0$3S72Q1_f!%Jf$S7!#M#-<!#G363MO3S74O1S75O1S76f@O2i2=7__arith!tB$=i2>7__sat38!s7$>i2?!s7&6!s7$?i2@!s7&4!s7$@i2A!s7&1!s7$Ai2B!s7%2!sj%Bi2C!s7&9!s7$Ci2D!sY&0!s7$D!s_'E!s=&2!s7$Ei2F!s7&3!s7$F!t@'G!s=&5!s7$G!th'H!s=&7!s7$H!u8'I2H!#3{$!&&c$!#=e:;Q2_Q62O1O2S77!#=e'77Q63O2S78!#=e9!sR'78!#=e'S79!t5<<!#LK43=!~k$7:!tJ%;!tJ,;Q1OQ7:O1S7<O2S7=!tR&S7>!tU4!s]&7=!tU&S7?!#?=8>O3S7@O1S7AO1S7!%|]$f0!t}9=Q2_Q7!%,|$7!%,|+7CQ7BO2S7!%,|&S7EQ66Q69Q6<Q6=Q6>Q6@Q6AQ6BQ6CQ6EQ6FQ6GQ6IQ!#:i'6QO2S7F!#:R+6S!#5`16`O2S7!#7i27H!#9m/6c!#9S37I!#9S/!#6&+!#9H%7JQ6WQ6YQ6ZQ6[Q!#7N=JO3S7KO1O1S7L!#7NCK!#;6%7M!#;r+S7NQ6fQ6DQ6gQ6?Q6hQ68p-0p-0!~3$!s%:2FQ6ig02?mS7Og02@YS7P!#64$ABS7Q!sJ$]O2S7RQ!s?$Q!s:&\O2S7S!s:1[O2!s1'WO2S7T!&M6$g02AkS7UO2Q2IQ6iO1O3S7V!#8e,BWS7W!so$!s+:!#9'$9O2S7Xf9g02C5S7YQ10O1O4S7Zf9Q!s5-[!s5/f9!sp'!s8%f2!s629!t+&7O2S7\O4S7]O4O4f1!t\7!sZ26O2S7^O4S7_!t6+!s@%4O2S7`f3!tf/a!t\6!s\15O2S7b!t,+8O2S7cO4!s$%Q!#;o%Q6m!#;:9CSS7d!#:J8!#:a?tQ10Q4!|6$eg02D7S7fg02D^S7g!sG,1;O2S7h!s4'MO2S7iO3S7j!#:r%!t4A!sq%7jQ6uO3S7kQ7f!s:'e!sz'dO2S7lO3!sw&!#<r-!uj8Q!ue9g02EAS7!sY8f;O6S7n!tzBlQ6zQ!#=C'!tVE!v~Ax!st$!uY%2Q2!$+q$!#>F%7o!t&mo!s}-p!s}`!w_&!xl%!#@Z$XO2!s1'LQ13Q4R!#43$qO2S7rO3!sC'\O2O3S7sQ7f!yp'[!tf-t!xAY!u|D!t<+1V!t<-uQ!xt:<O6!xD/~O8!s$%S7vO8O8Q70Q7!#?Q$!#?5$:!s+$;!#A]$i2J4__x!#c&$Ji2K4__x3!s4$Ki2L4__x4!s4$Li2M4__x5!s4$Mi2N4__x6!s4$Ni2O4__x7!s4$Oi2P4__x8!s4$Pi2Q4__x9!s4$Qi2R4__p!#C'$Ri2S4__p!tL%S!#82D1TQ1Kf6Q1Uf8f1O2S7w!#<P+wf0O2Q1Uf6f7!#[<'f:Q1_f8!#\]'_Q1l!#5v$xQ7x!sa&1UQ1XQ7qO2!%Sz$7yf7!#@F'!sV'zf!$=F$f6!#Qr0!s+A12<!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$SS7{f0Q1_!#<%5!$#8$7|O1S7}Q5!zz$~Q3op+03N!%jU+!#@,'!%N3+!#Sd&!#O:'7}Q2_Q!sq$80Q1O!s1&1f@p+02Hp+02kp+034p+03AfLOA!yY$=!#D_$!#D|$!#EA$!#Eo$!s+$B!s+$C!s+$D!s>-E!s+$F!sV-G!sh-!#E['T2Hr!y,$!#u_$!#CC2!#B8%7!%Hb&S82!#B,M7FQ7HQ7IQ!#@f4!#?cX!#>B+!#<Y6[f9Q7]O4!#;T'!u#$3!#=04!#<i+!#<_$cO4!#<W=7b!#>\-O4S8!#<KFQ!#<F\34O2S85Q7fQ!#;pJ!#;b,85!#9/+33O1O2S86!#;gcQ!#;GB86!#;G:!#5vF!#5n$!#5f$!#5^$!#5V$!#5N$!#5F$!#5>$!#56$!#5-$!#4~$Q!}s$7~Q3a!}K&!%IM&!{-+!}KA80Q!};'T!};~!};;!}5,n20!%O|'11000!s'$i2U1H!sK$U!sK&1!sK5Q1_Q5~Q2y!%9B$64Q79!#ky+!#NC$_Q7;Q1gO2!#f/$B!#f/%7<!#gv$!#M=SNO2!#M:,Q!#KL'!#^g/000!#M+0`!#M+2!#M%/!#Mk/!sC$!#L~66c!#La17LO2S8!%Ns+!#3b6Q10!#Jm&!#3L2!~P&!s6'6kf1!~P/!~IC!~2F15O2S88Q6vQ6x!~2'!#CM_!#Ar$NO2S89Q7fQ88!#@R&8:!}2,!#@Z83O6S8;!}MJR!vZ&7!#>A$Nf1O2S8<f3!#<r9R!#Tb'1l!#T\%M!#V[5NO3S8=O1S8>!#4S$!$TV%8?!zb&Q1OQ8>O!}P%3FO!#Zw$=i2V!#YF$4!#Z,$Vi2W!s7&!#ZU$W!|e'!|}+!#;RIX!#ZF%!v#%X!ss%i2Y!t+&!vD%Y!tC%!v8$!#ZW'7>Q7?!}0%7EQ82!uv3>!uv6?O3S8@O1S8!#Wl$8!&U~%8B!uv&!#XI4!sI%KQ1U!sL$OQ!sa'C!#[J&!}zTSO2S8DQ67Q6e!#Un%8!#mz07L!#Wm38!#mz0!}-,!#Wm%8G!}m97M!#WPCL!#mK&!#WM'8H!~+<!s%;2FQ6iQ7O!#Vk0VQ2^O1S8IO2S8J!sB'SQ!#Vt$Q!#Vm$!s`8^O2!s7'R!sz4WO1O2!sk$S8KO3S8L!ss+!#Wb&O3S8M!#@H>!s+%Zf9Q7^!#?p$!#W3'!#V{']!#?w-4!#U|,8N!#V|/!#A1$3O2S8O!#@b<!s6,cO4S8PO!#@b{7l!#@&+6u!#5e&!'2$%2S8QO3S8R!#UgM8RQ88O3S8S!#Ug,lQ7hO3S8T!#T/h8TQ6zQ!#k`%!#kU$eO1O3S8U!#7cgx!u1$l!srj!#T~'2!#T~,8V!s}mc!s}-W!#U}`!#U<-7!s}-X!#U<~Q10Q33!t<+Q7nO7S8Y!tAC!#<7-!tL\!{BJ8RQ6zQ!yu+O7S8Z!#Va&O8S8[!s/%!#Gmw!#UdF7Q1Uf!#w,$8\!#9}+\f2!#Ud$7f8!#m{%8]Q1_!#V:$9O2S8^!&?$$8_!#U=%!s;$`!#Uz%!s3$aQ8aQ1KQ7yf9!#Ug$8`!#U]$KQ1N!s:'!#9c%^O2Q8_!#UpBS8b!sA8!#V#[!#Uv:PO3O1S8cO1S8d!#Uv$8e!#UnP8dQ1OQ!si%fQ2_!s1&gp+03O!#K^$Mp+02Qp+02lp+035p+03BfMp+03HO!#KD$=!#@#&!#A9\!s+$X!sh-!#@{-!#Uw7!#?x&8C!#Uw%!#?hM8DQ8EQ8FQ!#>m4!#>2U!#<O@_!#<BHX!#;M$!#V-2!#;s%3Q8P!#=40!#;xx86!#3>N!#;L,86Q7eO3S8h!#;Lih!#4B/!#9Fe86!sr3!#5/~!#5/A8]Q8_Q8aQ!#32u8e!#W,P8dQ8fQ!~R0Vp+02Z!~R~!~RJ!#W<8!sF$!#W7?!#V{'7!#V{%7!#LG%g02Ee!#Iu%7:O1S8iQ5q!#L&NKQ6RQ6TQ6V!#3@26e!#3@4!#UL4!}v%!}r,!#A?E|!#>z'!zf9Q67f!#Q6$!w[~!vB}!#Xn96k!#57Y8;!vtBu!vt$wQ10!#;{%!#cp&S8k!$5`LQ7fQ!s`+!#WtO1Tf1!$QZ$!tM%lO2Q1Kf1!s5$!#Wz8!$&i&75O1S8mO2Q8mfJO!$1{$!xd~O5!tJ$`Q1aQ8iO2!s1&!u-%n!#<b>5!sN,o!#`9+5q!#T5'8n!#Sn+p!s/'q!#UV/5q!#UV4r!#UV0n!#UV2s!#>,\8p!zO$?f@!$=w$8t!#>:;!#T['8L!#Sw1!#>I>!#=c%6Q83O4f6!#>U,!sUA7^!sU%a!s,%!sD3!#?+&!sw-!#SZH!{HA!#N>$GO2S8!{S$!#QI+=O3S8v!#=1I!#~rD!#~=D!#|w[!#|B<8!#|B0!#O_su!#3Z'w!#4=F8u!#An4!#56:!swI!wf'O7!#O2+!#@ze!#@h:Kf1!}D$!#Ms%6O2S8xQ8x!#Ms%!s6$y!#|_+!s6$zf:O2S8{!s=,5!sg$f5f6!#}t%Q8z!#}$$8nO2!#}&q!#Mo;QO3S8|O1S8}O1S8~!#4e$!#Ay>~!#5z&~O2Q2nQ!s_$90fCp+02mp+036p+03CfNfOO!#7V$=i2Z!#f]%!#h,$Z!#6q$!#7',!#7mki2[!t9&!#9$$[!s+$!t?%U!#Ae+2n!#AK$91!x6%9!xA%O2g02FL!$`{%7@O1S92O1S93Q2AQ!s1%4!sK$G3S95!s`$3Q94!#N^$94Q9!%%C$!sA%!sl%8!sl$6O1S97!sl$!s1$8!sY&8Q97O!%$;I3!%N6%3!%N6$S99!$p9T3BO3S9!%N9%S9;!$p<<3!'Y,$9<!$p?B3!%N?93!%N?Z3!%N?&9!wi$=O!tV$>!$pB99=O1S9?!$pEE!sp'@!$pH9!sp%A!$pK9!sD%B!$pN9!sD%C!$pQ<!w:%S9D!$pQ-9D!z=&D!$wlY_!$hf5@O3O1S9EO1S9F!z0$!s1$G!zv%S!yd+>!ya%!&_T-7qO2S9H!$In5AO3S9IO1S9JO1S9K!vN$!s1$L!w,4J!w,%M!vT$!sJ$N!vA$!s1$O!#3d6!xd$@Q2_!sc+P!zy&!tB%QO1S9RQ2uQ!s1%Sp+01Df_fZf[fgfcp+01@fw!#C&;8oQ8qQ8rQ!#Ak7!#CH$7LO2S9TQ67Q8H!#C+%9U!#C+/8m!#C+39V!$\x58mO!$r608S9W!$JS;!#wA$!#|X0}!sg,S9X!#C?4Q8t!$Z1'!#JkR!#<AF!#W4&S9Y!#hXfu!#Ax2!#?UY6zg02H!#oL&7rO3S9Z!#Z`G9Z!#fx1!#>aDQ10!$xk%g!#7S$7yf!$tC&!wr$3~f2!|A&!'4z%9[!$+%&!#=<3f0!|u+p+03Bp!$dR$!t?$=i2\!#:T$7!$V}$\i2]!s7&!$WM$]i2^!s7&!sY%^i2_!s7&!u7%_i2`!s7%6!$Y1$`i2a!s7&!sj%ai2b!s7&!$Z-$bi2c!s7&!tE%c!s_'d!s=&!v4%di2e!t:&!#T'$e!t@'f!s=&!#~c$f!th'g!s=&!#>+$g!u8'h!s=&!tL%!$[|$\S9\!#SwG!}y0!}m$9TQ9UQ9VQ!|j5!|A%8pQ6g!|G$!|Ad~!#`q`9!#GO09]!{oC9]Q6~!zcP2yO2S9^Q8<!#9U&N!#mL$_f2!sC&_!zV;!#8<3TO3S9`O1S9aO1fHp!#~r$!tF$!#CY$\!xB%!x_%!x|%!s+$`!s+$a!s+$b!s+$c!s>-d!s+$e!sV-f!sh-g!sz-!y3+b!y3~!y34!$@jA!$$F1!$$m+!$$5$ZO2S9c!s:1YO2S9d!s:1XO2S9e!$$[$9f!$YC$!#SaL83f8!#SU,8!sC'`!s=/S9g!#SqA!$B/$S9h!sh,^f5!sh/i!t+/!s\&!s6+\!t</O4S9j!#kn]!#Qn9:O6S9k!#TiF19O2S9!$U3R!#T]~!#T]GnO7S9m!#3`_!#Wa%8O2S9nQ7fQ9!$$}g!$[f/|O2S9oQ6uO3Q6vQ9nO!#nhh7fQ9o!srh!$<T$QO2S9p!#6h1q!#6hCq!#6h'!s$1!#p:o!$G+%!$MSBTf8Q73!#VY'!xE$rQ9r!#?d%!s6$s!#J]'f8O2f=O2S9tQ1Kf8f6O!%6F+!s5%f9O3Q8`!sV$Qf8O!#}z'Qf!|B$uQ1_f!%{+$S9v!#VtK!s+5!#q}T!$U+%!#W@'9aO1S9w!#dx$9xQ3S!#W->9w!#J?&`O1S9yO1S9zQ2g!sm&{!'\M+1R!s:&|p+02bp+030p+039p+03FfQfSfTfUp+03KO!$J;$!#;%~!#;%5}!#K}Y!#;%C!#JQ6!$='P8JQ9f!$<e@VQ8I!$<K$!s<$!#;G'9dQ8K!#:{7!#:}@P!$#'8!#9}/!$#'$f3!#:++!#g71f1Q8!#g<b!$;S'9nO3!#}9r!#4P,!#E1C!$8rD!$8=D!$7`D8Y!#:#e1nO2S:0Q7f!#8ui!$&Q%QQ7i!#9t$:0!#9tl8Q!srg!#9i$7i!sr3!$8h-!#9Ly!$8iI_!$8d$3O!'k]$!#9S%1O2S:1!s3&:O2S:2Q:!#RF&:!#8x+!sC&3f>O2Q1Kf:!$89$G!w_$^f;!#9W-;O!$Ml/f:f;O2S:!'66%:4!#R|8!#9b~!#9b$!$+a+9x!#9LA9z!#91+9|Q9{!#]r'p+02cp+02g!#9:?!$\I$!#9:~!#9:4:5f3!#9<~!#9<2Q!$$TowQ8kO7S:6!|J+:6!#RVGTQ5eQ!$#;$!zj'!{<$7!%4L$!%NA$!yM/f0Q9wfQO!#WV$!wj~!wj78!wh~!whj!#;WH!#H>$3DO2S:9O3S::!#aj0:;!#6OB!#;;,!#He:~Q9YO7O8S:<!#XRHQ1Uf!td'=!$FL$:>Q:1!#`>'!#X]+!#44-S:?!y82!~~'!$7{'0!#XI~!#XI;:@!yF~!yF~!yF<7O2S:AO3S:B!yF2C!~W,!x[Q!sy$D!x[&EQ!x95;!#eH+5p!%U+$!ss$!x9~!x97F!x9~!x981!$jd:83!$jT-S:G!xQC8Z!#@`/!#@NF!tO&!#>G'!$QA$_Q8\!$g['!#>b,1f2O2S:H!#>b%H!#>b2!#>+'f0Q2_Q9a!x=%SfG!x:~!x:>I!#bp~!#bpi9c!$d_>!#bo'9eQ8KO3S:J!#NcK!#a?'!#b@59hf2Q!#an%!#aG_!#a+B9o!#`y~!#`y[!#`Zbu!#^Ql!#6z$9nQ88!#MN$!#w%4!#MN\!#OA'S:K!#MQe!$uj'!#>RB8wQ6~O7S:LO!#`<~!#`<O9_O2Q!#`2$9sQ!#_o$5!%5H$!#_o&9f7O2f6O3Q:3Q9uQ1TQ8`Q!#_T~!#_T?!#_AF!#^~-9|Q9z!#^y~!#^y\:M!#y1~!#y1h:L!#@k+L!zfCS:!%ZV$TQ5eQ9^O2S:OQ1TQ:7Q73!#;Z0S:Pf0Q2uQ9yO1fP!#LA~!#LA<Qf0!#cC~!#cCK!#;#':J!#vHG!#:d%!#b<&8Of7!#aw-!#v8?7Q7\O4f7Q8N!s,$!sD4!s6%^!sy1!#;TG!$Iv~!$Iv\9!$IvF!#:+H!#sJ&!#_`K!#9W-!#<&D!s}+S:R!#8ku!#_O<!$I6$8yQ8{!#8F+6f4O2f5O3Q7zQ1K!%Gq$!#8/u!#]mH{Q9zQ9|!#7j4TfUO!$G5$!#3C~!#3C3p+01Wp+01!s0$[p+01Op+01NOX!$FL,!$FC&99!'v-'0Q20g02IJS:Sp+03?!$D/,!uy'9>Q9?Q9@Q9AQ9BQ9CO9Q1{O5O!&Aw/f0!'H-,4O1Q24g02J]S:T!s<-O2dO3S:UO!&LT$6O1!sl:29Q24Q!sb%29!s]&V!&zj5!sX,>!sX->!sX&WO2Q9;O3Q2C!%lN$Q2Ef0!,,`%:U!s/'V!s/'W!,,{/2H!sy-H!sy$Q!,,j-!'eM%!tX'2!#^o$XQ!$Hu2!$Dc&i2i2R'!{e$iO2S:Y!wc6!$K$,A!$K$%@!&<8$!wz/Q!wu%@!wu6!$CF$B!%6>5CO3S:ZO1S:[!$@s$OQ:[!sX$!$Da/!sD'R!sD%2n!s-&r!s@%!xk;5!xB/S:\!sF3:!x'&S:]!sA3?O2S:^!$M9+:!&Fv$1!w~%!$L{':X!$L{%C!&>94!$Hf/iS:_!$O+IC!w&&B!$O+$:`!$O+I6L!$Nt%:a!$Nt=E!y$%b!$NtCB!$Nt9C!$NtZDQ2_Q6MO!tN$c!$Nl96MO1S:d!$NlE!sp'e!$Nl9!sp%f!$Nl9!sD%g!$Nl66N!$Nd<!w&%S:h!$Nd-:!&<h%:h!$NdUS:if0!|}0:`!|f7B!|f6:cQ:dQ:eQ:fQ:gQ6N!{p0!{V%!{A/:^Q!y2$!{$2!x{3!ty'S:jQ!z_7!&vA%3C!~c11!t{,C!~c<E!xs$P!~K'6P!~K5!sD'R!sD%2n!s-%6Q!uT+S:kQ!{uEO!}h8!{o+F!}h;S:l!}`JG!v#&F!&JvN6a!}]'m!}]>I!}]%n!}]DF!}]:G!}][H!wh$bO!&Jd<!sC$!}WF!sj7!}T+b!&Jd;!sA6!}N%c!}N>!vs$S:o!}N0!&C>%:o!}NXpf0!xa5F!xa&E!{b13!{b,E!{b<G!vx$_!{b+_!{b6_!{b+_!{b&_O1Q6`!{b-q!yn-2f4!#;,1!sC3:!#@/64Q2?O2Q!z@$!z=02f6f1O2Q!z73!vB%S:r!sm05!#<Q3s!sF3!tM85!tM%!{y+!%{J$!}a52f7!t\$!{y%J!}g9S:t!}eJK!x&&J!}eO7!'D[%S:u!}e>M!}e%v!}eDJ!}e:K!}e[LQ2_Q7!'DY;76!}`F7!'DT>7!'DT<7!'DT98m!}`=!vn%S:!,D`/:!,D`%:w!}`Xxf!&\_+f7!zS4y!z;08!zS:8!{z&u!zD5:!{z%v!z;7z!sk09!#E'-{!sA3!{[08=!{[;;!{[-!&uy5O2S:|!{YJO!{Y&N!{YO8|!{Y'}!{Y>Q!{Y%~!{YDN!{Y:O!{Y[PQ2_Q8}!#:@=!sC$!{^E!sj8!{^'!sj6!{^$90!{Y8~!{Y=!vn%S;!'`p/;!'`p%;!'`pVS;1!{Y/;!z4-;2!z40<!{<&}!y}3NQ!x%3O2S;!{y1=!zq2!#Nx-R!%[&%1O3S;4!{%3?!{%-!&tI5S;5!{#JS!{#&R!&f9Y3UO3S;!,5A&!{4=U!{4$;7!{4DR!{4:S!{4[T!#Ru%;6O1S;!'LR>;!'LRH;!'LR>;!'LR<;!'LR<;!'LR?!v}%S;!'LR/;!'LR%;!'LRVS;:!{F/?!zF+9z!z/%;!x41{Q!x$3S;<g02K@S;=!y}GV!y}&U!y}[XO3S;>!y}D!,48D!zK%!yz9V!yz[!,4A&;>O1S;?O!{R$@!y};?O1S;A!z$G!sp&B!z';!sp$C!z-;!sD$D!z1;!sD$E!z4>!+Lr$;F!z40F!z4&F!z4TS;GfAQ;=!y<>U!y<&T!#Is0BQ!,j\'!#?:1B!#Hk>B!#?o9B!#6t=WO3S;H!y}<2fD!#6w,W!z'HT!z':U!z'[V!z''HO1S;I!y9%J!z';IO1S;K!z'G!sp&L!z';!sp$M!z';!sD$N!z';!sD$O!z'>!w:$S;P!z'0P!z'&P!z'LS;Q!#P5%S!#P5;U!#dV5VO3S;RO1S;S!u|%T!v[$SO1S;U!vH4!sJ&V!v5$!sJ$W!uz$!s1$X!ug$!s1$YO9S;Zg02KZS;[!{V5!''D%3S!{V1AQ20Q;Z!#QG&;!#e-0A!#HN2;]!sF3!#@;+^!sA3!{`0!uh%_!#?L&`!{V6C!{V-!'+35S;a!{Y6SQ;ZO3S;b!{]6!'+:-S;c!sB+!w}&U!w}6;@Q;AQ;BQ;CQ;DQ;Ef1O:!si+d!|H/S;e!yy+Q;Z!|L0;TO5S;f!sF1!|6$;UO5S;g!s@1!|2$;VO5S;h!s@1!{x$;WO5S;i!s@1!{t$;XO5S;j!s@1!{p$;YO5S;k!s@1!{l/!&CB$;l!{l0!&x+%;l!{l8S;mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sf=Q;[Q;]Q;rf9!s1$^Q;qf5!s1$`Q;pf1!s1$aQ;of0!s1$bQ;ng02L5S;t!xG1g02MCS;uQ!s%-!||&<g02NES;v!w2&2S;wO3S;x!z-$bO1S;yQ;v!w6&2S;zO3S;{!sD$eO1S;|Q!sb&VO2S;}O3S;~!sD$iO1S<0!sb'WO2S<1O3S<!{0%mO1S<3!sb'XO2S<4O3S<5Q2q!sZ'YO2S<6Q!uD3Q<2Q2mQ<4!s@5;~Q2iQ<1!s@6{Q2eQ;}!s@6xQ2bQ;z!s@4!#4>1;wg02OB!sJ1!%QX=!%5TF!%DI4!+W^%O2S<7!&m0>`!sN'Q!&#[@a!&#[2!s+%S<8!&lvA!+S5%S<9!%6|3<:!%6|5<9!t20!sN$;!%6|;!t;2c!t;'<!uGDd!sQ'=!t>,S<>!$N`p!$Sp,8w!$MrJ!'-Z$<?Q:7!u}-!$Mg2NO2S<!%H/$!$3}~!$3}4<Ag02PNS<Bg02PlS<CQ2^Q<C!w[$!#7g+g02QKS<Df0!zD%EQ8nO2i2j1n!ue$j!{WZ<7Q<8Q<:Q!y+5!x+s!$Rx,!$SqN2aO2S<FO3S<GQ7f!%R@,!xoF:E!vf%f!&y%%<H!%\&2!xw3JO2S<I!sn$!xw~!xw7Jg02QkS<KQ1@Q;wO2S<Lg02RKS<M!#8U'<NO6S<O!{C$TQ1K!u2+!&RB$_f!-'f0<DQ!sv&!#7x$JO2O!+3v$!%OE$S[S<PQ<C!sL1@O2S<QO2!zE$!t412O2S<R!$\h$<E!#DZ'jf0!zu$M!sf'O6!s`3!#5k$f1!tn32^O1S<SO2S<T!td&T7S<UQ1TQ!t8+!uq$VO2!s;/2bO!t\$Wg02T^S<XQ<RQ<V!sF+!t6/10f!#5}$!xv$1S<YO2S<Z!t<$UGS<[Q<R!|s$UeS<\!$5b&_!s^/!s4$Q10Q<[!u>$f0O2O1i2k1y!sH$k!sN%S<]f2!&u/$!&O6%<^Q<TQ<Zg02VJS<_Q!$6t5U!t80!s19U!sS&!t$$g02W!sd&g02WS!$V{$0O2O4O2i2l1m!s]$l!wd%S<`!#CD,!s/'!so$!s5+O2Q<SQ<Yg02X7S<a!xk$!to'<DQ<D!tg:<C!sp&!#4L&!v#'bQ2^Q2a!t6'aO2O<S<cOBO<O6f0O4Q<W!#=>_<<O2S<d!#=#+<=!#:GCe!#<h:e!#<hAf!#;$&f!#<h4g!#<h6f!#<h4h!#<hJg!#?-Ih!uD3S<i!$EGD!#7b2!$^wD!$BF9:R!#7q@8QQ6zQ<G!$X&3g02X\S<j!t;u!#9411LQ46O1S<kO2!&VQ-!$DM94O6S<lO7S<m!$BHM!$B&-TQ1K!&3|$!#5D&f!#:b&nO2!+df%!sK$1!$l2,Uf1Q!tq$2O2f3O2S<o!#:B-!s+$!$Au$Rf0!&{X+2tf!#\2$fFQ1UQ2tQ4\!sk%S<p!sM-m!sM1mQ2H!#8Q'Y@S<q!tF$F!#7S+CO4S<r!ue$!#;L~!#;L3i2m3Hx!%Mo$mg02Y]!#IO'!#6J$sei2n2Hx!sH$!#A1$!s+%1g02ZeS<!#JL+!#;L0LO1O3eO9!#A^~!#A^h!%/k-!$]VD!|k,!#AEE<?!#6#&H!#A;0Q!#Fz~!#Fz<uQ<BQ<CQ2Z!#Fp,b!#9?'S<v!#C5%!#F`~!#F`~!#F`><G!#4R%4\O2S<wO3S<x!#F`[Q<H!so&y!#Fa3Q!#FO~!#FO<z!#E+&zO2S<{Q<M!#WV'<|O6S<}!#60'Q2b!#F?0b!#F90ZQ;KO!#F9,Q!#F42ZQ;AO2S<~!#F4/bf2O2S=0!#Dt%vO!#F-/Z!t`'A!#F--b!#F$0!tW$2ZO1S=1O2S=!tM&UQ1TQ!t#'=!t4$!'ha%!s;'!sc%!#76'=4Q<XQ=0Q=3!sI2!#B%,4\O1S=5O2S=6O2Q<[Q=0O1Q!#Eh<!#EC%<^Q=2Q=6Q!#E4^<`Q2bQ2b!#C6&bO2Q=1Q=5Q!#D;NbQ2ZQ4\!sk&!uu$<S=7!#C{,=4!~$[dQ<eQ<gQ!#A~4!#A+~!#A+3!~:@!#Q[%!$[Z'!#AVFx!$rZ4!#?f_Q<n!{'0<n!~y%=8!z{%!#?B;Q!#>2~!#>2:!s+$mQ<s!sZ%!#=k/Q!#=f/!~s%{!#=`~!#=`~!#=`A!#XF2dO2S=9O3S=:!#=yV!#XC$!sk$;!#>'~!#>'J=<!#>'&!#]u-e!#>'+==!#>'~!#>'~!#>'E=:Q<FO3S=>!#=x\=;!#Jg$=?!#=x~!#=xM=@!#<p&}O2S=A!#[F&VO2S=BO6S=C!#4B+2e!#=x0e!#]33L!#=x?^Q;BO2S=D!#=x/e!#=x$E!#<w%=O!#]$8B!#=x-e!#=x0eQ<SO2S=F!#=p-!sw'FO2S=G!#=p%E!#=M+e!#Wv$!tK$HQ<XQ=EQ=G!sI2<YO2S=I!#=`%E!#=`JFQ=I!#=`ceQ2e!#=`&e!#Zz&Q!#Yt/=H!#<w~!#<w~!#<wF=:!#<wS=>!#<wr!#UT$dO2S=J!z40=J!~&&K!#=%~!#=%~!#=%$!}|$=A!#=%~!#=%~!#=%QhO2S=LO3S=M!#=%\!sk$N!#=%~!#=%KO!#T-6i!#=%,P!#=%~!#=%~!#=%FMQ<wO3S=Q!#=%]N!#H$%R!#=%~!#=%NS!#;y%<!x-$T!#RA&WO2S=UO6S=V!#4L+2i!#=%0i!#S{3M!#S{BCO2S=W!#=%/i!#=%$X!#<0%P!#S{9C!#=%-i!#=%0iQ!#Ss$Y!#=%-!sw'YO2S=Z!#=%%X!#<^+i!#Ss,[Q<XQ=XQ=Z!sI2!#Sc$\!#=%%X!#=%JYQ=\!#=%ciQ2i!#=%&i!#Sc'!#Rz0[!#=%~!#=%~!#=%GM!#=%TQ!#=%xhO2S=]!#=%0]!~&&^!#=%~!#=%~!#=%$!}|$=T!#=%~!#=%~!#=%QlO2S=_O3S=`!#=%\!sk$aO!$+F3!%^;+3EO2S=!x6%!#7x~!#7x5c!#S>6m!#=;,d!#=;~!#=;t;!#=;O`!#S>%e!#=;T>!#=;&a!#H:%f!$1s7!xS-AO2S=!wK%!xS~!xS7h!#=M&4O2S=i!#Qn&XO2S=jO6S=k!#4p+2m!#=M0m!#SP3N!#SPBDO2S=l!#=M/m!#=M$m!#<T%d!#SP9D!#=M-m!#=M0m!#SP%n!#=M-!sw'nO2S=o!#=M%m!#=&+m!#SP,pQ<XQ=mQ=o!sI2!#SP$q!#=M%m!#=MJnQ=q!#=McmQ2m!#=M&m!#SP9p!#=M~!#=M5!%T</!}:3!%HC$6kf2Q83O4S=r!#=cv!&:u/!,_w%2S=sQ!#74$t!%EZ0=u!$'CL=t!~R$!#>75!$+^8<l!s@;!$'l95O6Q!$,RP!u5R!#::%H!$,JG6O6O7O7O7S=v!#@gOB012Si2o4__p!'jx$o!y13!}^%=a!#37+=f!}S$3}f3Q3}f4!$+T+1Uf2!#;Q%w!#AO0w!$+^'f!,vR%S=x!#AT:!s+$S!s+$of0Q<qQ<p!#36&!$,5&!$,d/!$'+'!$-~%!#78'fFfCO6S=y!ux$!#BL~!#BL]mQ<DQ=i!#BL~!#BL~!#BLQpO2S=zO3S={!#BL\!sk$|!#S41!#B:~!#B:<}!#XO6q!#B:,~!#B:~!#B:~!#B:F{!#XO$>0!#B:]|!#MK$>1!#XO4!#B$~!#B$;>2!#B$&6O2S>3!#Vm&YO2S>4O6S>5!#5o+2q!#B$0q!#XO3OO!#XOAEO2S>6!#B$/qf2O2S>7!#A/%~O!#XO8E!#B$-q!#B$0q!#XO$>8!#B$,!sw'>8O2S>!'JA%!s;'!s[%!#XO'>:Q<XQ>7Q>9!sI2=5O2S>;!#B$$>7!#B$I>8Q>;!#B$cqQ2q!#B$&q!#XO8>:!#B$~!#B$R!#Ap~=sQ=zO3S><!#XcS!sg%><!}u$!#A]4!#?,V!#>}?|!|4,>!{q$Q!#>=HQ!#=Q~!#=Qd!~L$>3!#=Q&;beS>!$kf$eQ;mQ1>Q;cg02[nS>>Q>6Q!$k04UQ2<Q<QO3S>?Q;yQ<~O3S>@Q;|Q=DO3S>AQ<0Q=WO3S>BQ<3Q=lO3Q1yQ2qO1S>Cf1Q>>Q=lQ!sD$!s4&WQ!s]$!s4&DQ!sv$!s4%<~Q!t7$!s4&Q!tR'f1f0O5!s$,Q;de!un/S>DQ<B!{H$uQ;_O1S>E!xN&!$ob$!$rN$T!$U;,!$rN'JQ;KQ;LQ;MQ;NQ;OO9S>!$I`+Q!$[\$!$yB+Q>F!$r#&K!s=3!$q|$L!s=3!$qy$M!s=3!$qv$N!s=3!$qs$O!s=3tQ2Zf0O5Q:!#7Y$!s$+i2p1z!u}$pS>GQ;[!$rM&uQ<5Q>CQ<6O3S>H!uI1T!t-0H!$tJ->I!s@1!$tJ+>J!s@1!$tJ+>K!s@1!$tJ+>L!s@1!$tJ+>M!s@1tQ2ZQ>EO5S>N!}P&1lQ>E!}Q$Q>E!$t@%S>OO2S>PO2S>QO2S>RO2S>SO2S>TO2g02]6S>!s{$<5!uj2!{y$6Q!sD&2!sD4mQ<4!sD&;~!sD4iQ<1!sD'{!sD4eQ;}!sD'x!sD4bQ;zg02^DS>V!-DV$!$~r/!sK$<AQ<JO7!s-%Q<uQ<!#CD0!-bB$<T!$?`$1KQ<v!$]3,!#CK~!#CKY!#Q99!#8O?!$>]$!$Ns'!sSB!'>R0!'O1<!#8d$Q10!vc'nQ<n!vc%=8f0!v\%1!$ic0O1S>!'8<$!#8,~!#8,3Q<{Q<|O6O=!xw&=<Q=C!#dQ/!xw,!-=j%==!xw~!xw~!xwE!$=q'!#q/A>!xw]=J!vc&K!xw/Q!xj~!xj==AQ=B!xj/OQ=V!~c:i!u,&P!xj~!xj~!xjFM!xjIQ!xj^]!vc&^!xj~!xjKTQ=U!xj/cQ=k!~V:m!u,&d!xj~!xj&!#JW8!#|-D!xfW:B!#JIM!#JC$8QQ:9O3!xq2S>X!#e'B!z?F!t0+=_O3S>Y!teN>Y!#r5$>Z!th2!#L$H!w<&!x_%:!%CM$!#cH$1Q3DO2!zl%S>[!y&'HQ=!+NO+=w!#rn$>\f!$q~0!#L9'!#ru,!yX+p+02[O3S>!zU%!{c%!{EniQ=j!{E/}Q>5!#519q!{E&~!{E~!{Eb!ywrzO3S>^!ywO^!#]r%_!yw_!yW/!#j=$pO2S>`!ya+>`!#^=%a!ya;Q!yFz>3Q>4!yF$;[Q>IQ>TQ!#IL+!#Ks%!#IF3!s>+!#I@1!s>+!#I:1!s>+!#I4$V!#I4&!s>'<uQ<zO7!s-%!#Bh;=2!#Bh/b!#<v~!#<v~!#<v4x!#BbS!$zj-!#<vI=8!#Bb,Q<n!#Bc~!#BcQ!xe%!#Bc9=2!#Bc/!xe~!xe~!xe>!#B]N!xeZ!#B]'!xe~!xeL!#B^+!xe%!#B^9=2!#B^/b!#:9~!#:9~!#:9;!xl$!#@|I!#@n$!xl-!#9uYy!#@N'>\Q<H!#9a~!#9a4!#@%,!xh%!#@%9=2!#@%/!xh~!xh~!xhE!#?mH!#?_$!xhg!#?U&>a!xh~!xh9!#?K0JQ>S!#?K,!#c~%!#?K3!s>+!#?K1!s>+!#?K$V!#?K&!s>'=<Q=@O7!s-%!#9L<F!#9L/e!#9L~!#9L~!#9L3!#>^$!#9LO!$r7+!#9LLK!#9L-=J!#9L~!#9LP!xe&!#9L:F!#9L/e!#3b~!#3b~!#3b:!xl%!#9LO!xl-!#3bX=?!#9L-=;!#9L~!#9L>!xh&!#9L:F!#9L/!xh~!xh~!xhE!#9LN!xhg!#9L,!xh~!xh8!#9L0KQ>R!#9L,!#v2%!#9L3!s>+!#9L$V!#9L&!s>'=OQ=SO7!s-%!#3M<Y!#3M/i!yc~!yc~!yc>Q!#3MTM!yccR!#3M/N!#3M~!#3M?!xh%!#3M:Y!#3M/!xh~!xh~!xhE!#3MO!xhf!#3M-N!#3M~!#3MBLQ>Q!#3M,!$&?%!#3M&V!#3M&!s>'=cQ=hO7!s-%!yK=n!yK0m!#EC~!#EC~!#EC4e!xo${!yDI0!sS$`!#ECS1U!$jL%lO2S>b!#k<%c!s;&pO2S>d!v|%1UQ>d!#dy%eQ>b!#Em+!#kQ,O1S>!y'%!#Ez~!#Ez4!z#1MQ>P!yg'5!$0~'!yY$2O7!sI$NQ>O!zJ-!$1/%!#:q3!s>+!#M?1!s>+!#ed1!s>+!$/r1!s>+bQ;z!s>%!$/g%!s@+!$/p&;wp+020!z|~!z|S!$PuwsO2O3S>g!zp'!$PrTsO2S>h!#4}0!$Pr~!$Pr<>i!wt~!wtj!$PFP>g!#qR%jQ!$PF[>h!#34%k!$PF~!$PFNlQ<AQ<O!#EK51UQ2t!$NO%m!#wY,Q1KQ<EQ2t!#?r~!#?rW!#9IV!$#V+A!$#V1!s^A:!%;n0O7S>n!#A@_!ym&!$%\Q!$#u$oQ7fQ!#3>+!$#uV!$#k$7!$#k$Q1KQ:=!#xj$S>!%j1$KQ>k!%kA$!$db&aO2S>qQ>h!#Aw8!$;{,!'X^/[O3S>!%#1-!#;9l<LQ<NO6O=Q>iQ>l!$Ad;>m!$Ad/!{0~!{0Z!ybh>o!ybN>oQ<w!{h%!y_[!y?-Q>q!#AX+!$Z?$!y><Q!x{{!$Ah'!x{%!#}~:>m!#}~/!x{~!x{~!x{D!$,k+9O3S>s!y1OsQ<F!y1m!#3C$dO2S>t!y;,t!-+l$!y;~!y;8!#~T+!y;&!#l-9>m!#l-/!y;~!y;~!y;NLO3S>u!y;Ou!#3Fo!y;%hO2S>v!y;,v!#3P~!#3P<!#l\+!y;&!#`59>m!#`5/t!#S~~!#S~~!#S~3!y4%!#SQ'!#TSF!xs-!#S~SsO2S>w!#GP%xQ>!#=A%>cQ>w!#Si+Q!#S\~!#S\;!#`G+!xz&!#Yz9>m!#Yz/!xz~!xz~!xz>!#YzN!xzV>xQ!#Y[&>e!xe~!xeK!#YC+!x+;!wx/!x80!x+I8!'[t6:NQ!'ZA&!&fc1!/ro%feO!'ZS~!'ZS9!'W3&!'W9%1TQ!&]%$!&\m$!&\Y$!&\E$!&\1$!&[u7>EO5Q>!$i+1eS>yQ;lg02_QQ;RfEO2O6!t=1O4O4i2q3R1f!yK$qi2r3R1d!s3$r!&Bl$!,3p'10!-N'$00!$w:$Ui2s3R1b!s3$s!sSEt3R1!-I]$t!sSEu3Hms!s3$u!sS'1!sS:!s+$3!sy7!sO%i2v1!wW%vi2w3Hlt!sX$wf0O1Q1KQ9GQ9FO2g02`l!&ea'!+jk%9HQ9KQ9LQ9MQ9NQ!+id79PQ9RQ!+i:;9\Q9bQ9}Q:5f3Q:8Q:@Q:FQ:IQ:MQ:Qf0!'T$<WQ!'OF':_Q!'EO&!'Cl$:kQ:lQ:pf0Q:qQ!'87$:sQ:tQ:xf0Q:yQ!'/Q$:{Q:|Q;1f0Q;2Q!'#W$;4Q;5Q;:f0Q;;Q;<Q!&w[$!&qG,;QQ;ZQ;[Q;\Q!&ai[Q!$ua-!$sE'>EQ>GQ!zY'b@!zY>!zR%!zKI!zDI!z=I!z6i!z1'x3Hg!$vI$xf0O1i2y1si2z1ln200112y01021112z!s'$!s]$yi2{4Hh6!+eH${i2|3Hn!&>p$|i2}5Hhv!-AY%}i2~8lf_ffok!tg%~i307lf_msg!s7$30i316lf_dc!s6%1i326lf_l!s6&2i338lf_sane!s8%3i34!sH$b!s6%4i359lf_wnext!s9%5i36!s9$hav!s\&6i378lf_bits!s8%7i388lf_hold!s8%8i39!s]$siz!s]&9i3:<lf_put_lef!t-&:i3;7!s<%!s7%;i3<!s`$in_!te&<i3=;!s9&len!s;%=i3>8lf_!sM,>i3?8lf_!u3,?i3@:!sJ%!s^+@fAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2!xX$Bi3A9!s`+i3B7!t#&i3C7!tD&i3D:!td,i3E8!u,'i3F6!uJ%i3G;!uj-i3H8!v4'i3I7!vR&i3J7!vo&i3K8!w5'i3L8!wT'i3M5!wp$i3N7!x3&i3O!s:$ci3P5!xg$i3Q6!y%%i3R7!yE&n10!zr'B113A13B13C13D13E13F13G13H13I13J13K13L13M13N13O13P13Q13Ri3S3V19!v_$Si3T3V27!s3$T!{~+0!|L9i3U3V2!wA%U!#8^C3V3V21!sS$V!sSEW3V18!sS$W!sS=i3X2F4!sL$Xi3Y2F3!s2$Y!u/EZ3F2!s_%Z!#3&Bi3[3F2!t$%[!sSE\2F!vj%\!u[E]3F22!sS$]!t#E^3F26!sS$^!t$E_2F!t#%_!v\?`5Mrng!wZ%`i3a!s5$!x>%a!s^?b4_H1!t-%bi3c4_H1!sk%ci3d4_H1!sj%di3e3MmS!s3$ei3f3MmZ!s3$fi3g3MmF!s3$gi3h3_H!vT%hi3i3_H!xi%ii3j3_H!zM%ji3k3_H!uy%ki3l3_H5!s3$li3m4Mrng!s4$mi3n3Mnx!s3$ni3o3_H!xY%oi3p3_H!x9%pi3q3_H!u<%qi3r3Mwh!s3$ri3s3Mws!s3$si3t3_H!uU%ti3u3_!-PL$3ui3v2_H!s2$vfDfCfB!#4,GEi3w6bm_rodi3x7bm_modei3y7bm_lasti3z8bm!#3O&{!s2$!#39$|9bm_windowi3}6!s3%i3~5bm_ini407bm!#4x$418!s:$rngi426bm_ctxi436!s<$pi445bm_zsi457bm_tabsi465bm_fri478bm_map_fi48!s2'Zi49!s2'Si4:!s2'Wi4;!s2'Ci4<7bm_arrsn4!yN%!yS%E113w13x13y13z13{13|13}13~14014114214314414514614714814914:14;14<i4=3HM'pB214=!'@XEf{Q1zfz!'9SVf}O3S>!0nvA}!'%p4!sO$!'%m+fz!'2E5f{!'2BVf|!'-_%>zO1S>!05K>>!05KH>!05K>>!05K<>!05K<>!05K?!vn%S>!05K/>!05K%>!05KVei4>3DfS!y%$>i4?3DfZ!s3$?i4@3DZ!s@%@i4A3NI!~a$4Ai4B3NI!~a$4B!#8vC4C3NI!t?$4C!sSED3NI1!sS$D!#7H>2!sS$E3C!tU&Ei4F3C!t5&F!t5EG3C!t5&G!sS?!t5%H3CW!t5%Hi4I3CW!t5%I!t5EJ3CW!t5%J!t5EK3CS!t5%Ki4L3CS!t5%L!t5EM3CS!t5%M!vSEN3CZ!t5%Ni4O3CZ!t5%O!t5EP3CZ!t5%P!uDEQ4Csp!yG%Qi4R4Cs!%^X$4R!t7ES4Cs!-Ih$4S!sTET4Cs!-JL$4!#BM'1!uu<U2LF!sR$Ui4V3Hlf!s3$Vi4W3Hhv!s3$Wi4X3Hmd!s3$Xi4Y2HV!s2$Yi4Z2H!se%Zi4[2HM!s2$[i4\1!s1%\i4]1R!s1$]i4^2I!tu$4^i4_!#Uy$4_o").
Qed.

  (* the IBFIX registers inflate_fast keeps (J6S IfSpec's if_kept) *)
  Lemma lf_kept : forall k, In k [3; 4; 9; 27; 23; 24; 19]%bv -> In k if_kept.
  Proof.
    intros k Hk. cbn [In] in Hk. repeat (destruct Hk as [E|Hk]; [subst k; unfold if_kept; cbn [In];
                                         repeat (first [left; reflexivity | right]) |]). contradiction.
  Qed.

  (** ** From inflate_fast's return to the dispatch, over the call's result X *)
  Lemma lf_post_part : forall (b : ibst) (I0 : Z) (R2 : bvmap 5 word) (M M1 M2 : word -> option byte) (u : isu) (X : iw),
    IBMEM v b I0 M -> lf_facts b -> is_mode (w_s (b_w b)) = LEN ->
    0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63 ->
    ir_have (w_r (b_w b)) < 2 ^ 31 ->
    back_fast (b_w b) = lf_back (lf_unshift (lf_c (b_w b)) X) ->
    ic_avail_in (w_c X) = ir_have (w_r (b_w b)) - ic_next_in (w_c X) ->
    ic_avail_out (w_c X) = ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) - ic_next_out (w_c X) ->
    ic_next_out (w_c X) <= is_wsize (w_s (b_w b)) ->
    0 <= ic_next_in (w_c X) <= ir_have (w_r (b_w b)) -> 0 <= ic_next_out (w_c X) <= bc_WN v ->
    is_mode (w_s X) = LEN \/ is_mode (w_s X) = TYPE \/ is_mode (w_s X) = BAD ->
    ic_msg (w_c X) = MSG_NULL \/ fast_msg (ic_msg (w_c X)) ->
    is_lens (w_s X) = is_lens (w_s (b_w b)) -> is_work (w_s X) = is_work (w_s (b_w b)) ->
    is_codes (w_s X) = is_codes (w_s (b_w b)) -> is_wnext (w_s X) = is_wnext (w_s (b_w b)) ->
    is_sane (w_s X) = is_sane (w_s (b_w b)) ->
    0 <= is_hold (w_s X) < 2 ^ is_bits (w_s X) -> 0 <= is_bits (w_s X) < 8 ->
    agree_out (lf_F v) M M1 -> (forall x : word, M x <> None -> M1 x <> None) ->
    agree_out (FFall (bc_sp v - IB_FRAME - 112) (bc_W v) (bc_WN v) (bc_ZP v) (bc_S v)) M1 M2 ->
    (forall x : word, M1 x <> None -> M2 x <> None) ->
    cells DPImg.psegs M2 (bc_W v) 1 1 (bc_WN v) (arr_get (ic_outbuf (w_c X))) ->
    cell DPImg.psegs M2 (bc_ZP v) 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) ->
    cell DPImg.psegs M2 (bc_ZP v + 8) 4 (ic_avail_in (w_c X)) ->
    cell DPImg.psegs M2 (bc_ZP v + 24) 8 (bc_W v + ic_next_out (w_c X)) ->
    cell DPImg.psegs M2 (bc_ZP v + 32) 4 (ic_avail_out (w_c X)) ->
    isl_scalars_w DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) (sfill (w_s X) u) ->
    cell DPImg.psegs M2 (bc_ZP v + 48) 8 (msg6p_addr (ic_msg (w_c X))) ->
    IBFIX v R2 ->
    exists R3 M3, msteps DPImg.psegs (mkst R2 (zw lf_A) M2 s6p_rom) (mkst R3 (zw pcb_disp) M3 s6p_rom)
      /\ ib_mframe v M M3 /\ IBMEM v (bset_w b (back_fast (b_w b))) I0 M3 /\ IBFIX v R3
      /\ IBVARS v (back_fast (b_w b)) R3 /\ getr R3 10 = zw (is_mode (w_s (back_fast (b_w b)))).
  Proof.
    intros b I0 R2 M M1 M2 u X HM LF Hmd Hnx63 Hhv31 EB Ehv' Elf' Hout' Pnin Pnout Amode Amsg El Ew Ec Ewn Es Ph Pb
      HA1 HG1 PA PG Pout Q0 Q8 Q24 Q32 Pisl Pmsg HF2.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmF _ _ _ _ _].
    (* back to the dispatch *)
    pose proof HF2 as (R2_2 & R2_26 & R2_22 & R2_9 & R2_23 & R2_24 & R2_3 & R2_4).
    pose proof (islw_hold DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) as Qh.
    pose proof (islw_bits DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) as Qb.
    pose proof (islw_mode DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) as Qmd.
    cbn [sfill is_hold is_bits is_mode] in Qh, Qb, Qmd.
    assert (Hh8 : 2 ^ is_bits (w_s X) <= 2 ^ 8) by (clear - Pb; apply Z.pow_le_mono_r; lia).
    assert (Hmd31 : 0 <= is_mode (w_s X) < 2 ^ 31)
      by (clear - Amode; destruct Amode as [E|[E|E]]; rewrite E; unfold LEN, TYPE, BAD; lia).
    pose proof (bx_d_fS v C) as DfS. unfold IB_FRAME in DfS, R2_2 |- *.
    assert (Hnxp : 0 <= I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X) < 2 ^ 63) by (clear - Pnin Hnx63; lia).
    assert (Bfr : 0 < bc_sp v - 240 < 2 ^ 63) by (clear - Csp1 Csp2; unfold IB_FRAME in Csp1; lia).
    assert (Bzp : 0 < bc_ZP v < 2 ^ 63) by (clear - CZ1 CZ2; lia).
    assert (Bs : 0 < bc_S v < 2 ^ 63) by (clear - CS1 CS2; lia).
    assert (Bhv : 0 <= ic_avail_in (w_c X) < 2 ^ 31) by (clear - Ehv' Pnin Hhv31; lia).
    assert (Bput : 0 <= bc_W v + ic_next_out (w_c X) < 2 ^ 63) by (clear - Pnout CW1 CW2; lia).
    assert (Blf : 0 <= ic_avail_out (w_c X) < 2 ^ 31) by (clear - Elf' Hout' Lpl Lws CW3 Pnout; lia).
    assert (Bh : 0 <= is_hold (w_s X) < 2 ^ 64) by (clear - Ph Hh8; lia).
    assert (Bb : 0 <= is_bits (w_s X) < 64) by (clear - Pb; lia).
    assert (Bds : bc_S v + 108 <= bc_sp v - 240 + 128 \/ bc_sp v - 240 + 136 <= bc_S v + 8) by (clear - DfS Csp1; lia).
    assert (Bmf : forall x : word, bc_sp v - 240 + 128 <= bv_unsigned x < bc_sp v - 240 + 136 -> M2 x <> None)
      by (intros x Hx; apply PG, HG1, MmF; unfold IB_FRAME; lia).
    destruct (lf_post M2 R2 (bc_sp v - 240) (bc_ZP v) (bc_S v)
                (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) (ic_avail_in (w_c X))
                (bc_W v + ic_next_out (w_c X)) (ic_avail_out (w_c X)) (is_hold (w_s X)) (is_bits (w_s X))
                (is_mode (w_s X)) R2_2 R2_9 R2_26 Bfr Bzp Bs Hnxp Bhv Bput Blf Bh Bb Hmd31 Bds Q0 Q8 Q24 Q32 Qh Qb Qmd
                Bmf)
      as (R3 & Hms3 & R3_18 & R3_21 & R3_20 & R3_27 & R3_19 & R3_10 & R3f).
    exists R3, (wbytes M2 (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)))).
    split; [exact Hms3|].
    rewrite EB.
    (* the writes: LEN's stores, inflate_fast's zones, next in the frame *)
    pose proof (bx_d_fZ v C) as DfZ. pose proof (bx_d_fW v C) as DfW. unfold IB_FRAME in DfZ, DfW, Csp1.
    assert (HA23 : agree_out [(bc_sp v - 240 + 128, 8)] M2
                     (wbytes M2 (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X))))).
    { apply agree_out_wbytes; [apply agree_out_refl | clear - Bfr; lia | rewrite length_Z_to_le_bytes; clear - Bfr; lia|].
      intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. lia. }
    assert (HG3 : forall x : word, M x <> None ->
                  wbytes M2 (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X))) x
                  <> None) by (intros x Hx; apply wbytes_grows, PG, HG1, Hx).
    assert (HA3 : agree_out (lfw_F v) M
                    (wbytes M2 (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X))))).
    { apply (agree_out_trans _ M M2).
      - apply (agree_out_trans _ M M1 M2).
        + eapply agree_out_weaken; [exact HA1|]. intros x Hx. cbn [in_franges lf_F lfw_F] in *. unfold IB_FRAME. lia.
        + eapply agree_out_weaken; [exact PA|]. intros x Hx. unfold FFall in Hx.
          cbn [in_franges] in Hx. cbn [in_franges lfw_F]. unfold IB_FRAME in *. lia.
      - eapply agree_out_weaken; [exact HA23|]. intros x Hx. cbn [in_franges lfw_F] in *. unfold IB_FRAME. lia. }
    (* M2's cells, in M3 *)
    assert (T3 : forall a w0 v0, cell DPImg.psegs M2 a w0 v0 -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                 disj_franges [(bc_sp v - 240 + 128, 8)] a (Z.of_nat w0) ->
                 cell DPImg.psegs (wbytes M2 (zw (bc_sp v - 240 + 128))
                                 (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)))) a w0 v0).
    { intros a w0 v0 H Ha Haw Hd. exact (cell_agree_out DPImg.psegs _ _ _ a w0 v0 HA23 Hd Ha Haw H). }
    assert (DjS : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 -> disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n J1 J2 x Hx Hin. cbn [in_franges] in Hin. clear - J1 J2 Hx Hin DfS. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n J1 J2 x Hx Hin. cbn [in_franges] in Hin. clear - J1 J2 Hx Hin DfZ. lia. }
    split.
    { split; [exact HG3|]. intros x X1 X2 X3 X4 X5. apply HA3. intros Hin. cbn [in_franges lfw_F] in Hin.
      unfold IB_FRAME in *. lia. }
    split.
    { apply (ibmem_lenfast v C b I0 M _ (lf_back (lf_unshift (lf_c (b_w b)) X)) HM HA3 HG3).
      all: cbn [lf_back lf_unshift w_s w_c w_r iset_window is_mode is_last is_wsize is_whave is_window is_lencode
                is_distcode is_lenbits is_distbits is_codes is_lens is_work is_wnext is_sane icset_input icset_next_in
                ic_input ic_next_in ic_avail_in ic_msg ic_outbuf irset_bits irset_hold irset_have irset_next irset_left
                irset_put ir_next ir_have lf_c icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      - apply T3; [exact Qmd | lia | lia | apply DjS; lia].
      - apply T3; [exact (islw_last DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia | apply DjS; lia].
      - apply T3; [exact (islw_wsize DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia | apply DjS; lia].
      - apply T3; [exact (islw_whave DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia | apply DjS; lia].
      - apply T3; [exact (islw_window DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia | apply DjS; lia].
      - eapply cells_agree_out; [exact HA23 | | lia | lia | lia | exact Pout].
        intros x Hx Hin. cbn [in_franges] in Hin. clear - Hx Hin DfW CW3. lia.
      - try change (ic_next_in (lf_c (b_w b))) with (ir_next (w_r (b_w b))).
        replace (I0 + (ic_next_in (w_c X) + ir_next (w_r (b_w b))))
          with (I0 + ir_next (w_r (b_w b)) + ic_next_in (w_c X)) by lia.
        apply cell_write_same; clear - Bfr; unfold IB_FRAME; lia.
      - rewrite <- (lf_msg_addr _ Amsg). apply T3; [exact Pmsg | lia | lia | apply DjZ; lia].
      - intros Hm. rewrite !ib_codeptr_addr.
        split; [apply T3; [exact (islw_lencode DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia
                          | apply DjS; lia]|].
        split; [apply T3; [exact (islw_distcode DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia
                          | apply DjS; lia]|].
        split; [apply T3; [exact (islw_lenbits DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia
                          | apply DjS; lia]|].
        apply T3; [exact (islw_distbits DPImg.psegs IB_LENFIX IB_DISTFIX M2 (bc_S v) (bc_W v) _ Pisl) | lia | lia
                  | apply DjS; lia].
      - reflexivity.
      - clear - Pnin; lia.
      - clear - Bhv; lia.
      - rewrite Ehv'. clear - Pnin; lia.
      - exact El.
      - exact Ew.
      - exact Ec.
      - exact Ewn.
      - exact Es. }
    split.
    { unfold IBFIX. unfold IB_FRAME. rewrite !R3f by reflexivity. exact HF2. }
    split.
    { unfold IBVARS. cbn [b_w bset_w lf_back lf_unshift w_s w_c w_r irset_bits irset_hold irset_have irset_next
                          irset_left irset_put ir_hold ir_bits ir_have ir_put ir_left icset_input icset_next_in
                          ic_avail_in ic_next_out ic_avail_out iset_window is_hold is_bits].
      split; [exact R3_18|]. split; [exact R3_21|]. split; [exact R3_20|]. split; [exact R3_27 | exact R3_19]. }
    cbn [b_w bset_w lf_back lf_unshift w_s iset_window is_mode]. exact R3_10.
  Qed.

  (** ** From inflate_fast's entry to the dispatch *)
  Lemma lf_call_post : forall (b : ibst) (I0 : Z) (R1 : bvmap 5 word) (M M1 : word -> option byte) (u : isu),
    IBMEM v b I0 M -> lf_facts b -> is_mode (w_s (b_w b)) = LEN ->
    ir_put (w_r (back_fast (b_w b))) <= is_wsize (w_s (b_w b)) ->
    0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63 ->
    ir_have (w_r (b_w b)) < 2 ^ 31 -> 6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) ->
    iff_pre_bk DPImg.psegs IB_LENFIX IB_DISTFIX ROD6P_LO ROD6P_HI IMG6P_TOP M1 (FR - 112) (zw lf_A)
      (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) (bc_ZP v) (bc_S v)
      (I0 + ir_next (w_r (b_w b))) (bc_W v) ->
    cell DPImg.psegs M1 (bc_ZP v + 48) 8 (msg6p_addr (ic_msg (ib_normc (lf_c (b_w b))))) ->
    agree_out (lf_F v) M M1 -> (forall x : word, M x <> None -> M1 x <> None) ->
    IBFIX v R1 -> getr R1 1 = zw lf_A -> getr R1 10 = zw (bc_ZP v) ->
    getr R1 11 = zw (is_wsize (w_s (b_w b))) ->
    exists R3 M3, msteps DPImg.psegs (mkst R1 (zw AddrP.f_inflate_fast) M1 s6p_rom) (mkst R3 (zw pcb_disp) M3 s6p_rom)
      /\ ib_mframe v M M3 /\ IBMEM v (bset_w b (back_fast (b_w b))) I0 M3 /\ IBFIX v R3
      /\ IBVARS v (back_fast (b_w b)) R3 /\ getr R3 10 = zw (is_mode (w_s (back_fast (b_w b)))).
  Proof.
    intros b I0 R1 M M1 u HM LF Hmd Hout Hnx63 Hhv31 Hhv Hlf B Hmsg HA1 HG1 HF1 R1a R1b R1d.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof (lf_s_proj (b_w b)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15).
    assert (Hir : 0 <= ir_out (lf_r (b_w b)) < 2 ^ 32) by (cbn [lf_r ir_out irset_out]; rewrite P3; lia).
    assert (H2 : getr R1 2 = zw (bc_sp v - IB_FRAME - 112 + 112)).
    { rewrite (proj1 HF1). f_equal. ring. }
    assert (H11 : getr R1 11 = zw (ir_out (lf_r (b_w b)))) by (cbn [lf_r ir_out irset_out]; rewrite P3; exact R1d).
    assert (Hok : ff_ok_bk (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) = true)
      by (rewrite ff_ok_bk_sfill; exact Lok).
    destruct (inflate_fast_bk_spec_g_ok IB_LENFIX IB_DISTFIX M1 (bc_sp v - IB_FRAME - 112) (zw lf_A)
                (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) (bc_ZP v) (bc_S v)
                (I0 + ir_next (w_r (b_w b))) (bc_W v) R1 B Hmsg Hir R1a H2 R1b H11 Hok)
      as (R2 & M2 & Hms2 & R2sp & R2k & HP).
    (* the model's facts about the call *)
    pose proof (inflate_fast_bk_keep (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))
      as (K0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14).
    pose proof (inflate_fast_bk_avail_in (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ltac:(cbn [ib_normc lf_c ic_avail_in icset_next_in icset_input icset_avail_out icset_next_out
                             icset_outbuf icset_avail_in]; lia)) as Ain.
    pose proof (inflate_fast_bk_avail_out (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))
                  ltac:(cbn [ib_normc lf_c ic_avail_out icset_next_in icset_input icset_avail_out icset_next_out
                             icset_outbuf icset_avail_in]; lia)) as Aout.
    pose proof (inflate_fast_bk_mode (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))) as Amode.
    pose proof (inflate_fast_bk_msg (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b))) as Amsg.
    pose proof (back_fast_normc (b_w b)) as EB.
    pose proof (inflate_fast_bk_sfill (lf_s (b_w b)) u (ib_normc (lf_c (b_w b))) (lf_r (b_w b))) as ES.
    (* both results as bound variables (generalize, not remember: remember leaves a let the kernel unfolds) *)
    revert K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 Ain Aout Amode Amsg EB ES HP.
    generalize (inflate_fast_bk (mkW (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))) as W1.
    generalize (inflate_fast_bk (mkW (lf_s (b_w b)) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)))) as X.
    intros X W1 K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12 K13 K14 Ain Aout Amode Amsg EB ES HP. subst W1.
    unfold FPOST_w in HP. cbv zeta in HP. cbn [w_s w_c w_r] in HP.
    destruct HP as (Er & Ein & _ & Eol & Eob & Pout & Q0 & Q8 & Q24 & Q32 & Pisl & Pmsg & PA & PG & Pnin & Pnout & Ph & Pb).
    cbn [ib_normc lf_c ic_next_in ic_avail_in ic_next_out ic_avail_out ic_msg ic_input ic_outbuf icset_next_in
         icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in] in Ain, Aout, Amsg, Pnin, Pnout, Eol, Pout, Ein.
    rewrite arr_len_init in Pnin. rewrite P5, Lwl in Eol, Pout, Pnout. rewrite P1 in Amode. rewrite Lmsg in Amsg.
    assert (Ehv' : ic_avail_in (w_c X) = ir_have (w_r (b_w b)) - ic_next_in (w_c X)).
    { rewrite Ain, Z.add_0_l. apply wrap32_id. lia. }
    assert (Hout' : ic_next_out (w_c X) <= is_wsize (w_s (b_w b))).
    { rewrite EB in Hout. cbn [lf_back lf_unshift w_r w_c irset_bits irset_hold irset_have irset_next irset_left
                               irset_put ir_put ic_next_out icset_input icset_next_in] in Hout. exact Hout. }
    assert (Elf' : ic_avail_out (w_c X) = ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) - ic_next_out (w_c X)).
    { rewrite Aout. apply wrap32_id. lia. }
    clear Ain Aout.
    (* back to the dispatch *)
    assert (HF2 : IBFIX v R2).
    { unfold IBFIX. split; [rewrite R2sp; f_equal; ring|].
      rewrite !R2k by (apply lf_kept; cbn [In]; repeat (first [left; reflexivity | right])).
      exact (proj2 HF1). }
    rewrite Z.add_0_r in Q0.
    cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in] in PA.
    rewrite P5, Lwl in PA.
    cbn [sfill is_hold is_bits] in Ph, Pb.
    assert (Pnin' : 0 <= ic_next_in (w_c X) <= ir_have (w_r (b_w b))) by (clear - Pnin Lil; lia).
    rewrite Hmd in Amode.
    destruct (lf_post_part b I0 R2 M M1 M2 u X HM LF Hmd Hnx63 Hhv31 EB Ehv' Elf' Hout' Pnin' Pnout Amode Amsg
                (eq_trans K11 P11) (eq_trans K12 P12) (eq_trans K10 P10) (eq_trans K4 P4) (eq_trans K13 P13) Ph Pb
                HA1 HG1 PA PG Pout Q0 Q8 Q24 Q32 Pisl Pmsg HF2)
      as (R3 & M3 & Hms3 & HMF & HM3 & HF3 & HV3 & H10').
    exists R3, M3. split; [exact (msteps_trans DPImg.psegs _ _ _ Hms2 Hms3)|].
    split; [exact HMF|]. split; [exact HM3|]. split; [exact HF3|]. split; [exact HV3 | exact H10'].
  Qed.

  (** ** The arm *)
  Theorem len_fast_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    6 <= ir_have (w_r (b_w b)) -> 258 <= ir_left (w_r (b_w b)) -> lf_facts b ->
    (* the fast path stays in the window's free room (the invariant's preservation over back_fast needs it too) *)
    ir_put (w_r (back_fast (b_w b))) <= is_wsize (w_s (b_w b)) ->
    mapped M (FR - 4096) 4096 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hmd Hhv Hlf LF Hout Hstk.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    destruct (lf_pre_any b I0 R M HM HF HV Hmd Hhv Hlf LF)
      as (R1 & M1 & Hms1 & R1a & R1b & R1d & R1f & HA1 & HG1 & C0 & C8 & C24 & C32 & C80 & C88 & C64 & Hwh1).
    pose proof LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ _ _ Mrng _ _ Mzs _ _ MmF _ _ _ _ _].
    destruct Mrng as (Mrng0 & Mrng1). destruct Mzs as (Zm & Zs).
    assert (Hhv31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hnx63 : 0 <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) < 2 ^ 63)
      by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    destruct (lf_pre_bk v C b I0 M M1 HM Hmd ltac:(lia) Hlf Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn
                (proj1 Llb) (proj2 Llb) Lsn Llc Ldc Hstk HA1 HG1 C0 C8 C24 C32 C80 C88 C64 Hwh1) as [u B].
    pose proof (lf_s_proj (b_w b)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15).
    (* inflate_fast *)
    assert (Hmsg : cell DPImg.psegs M1 (bc_ZP v + 48) 8 (msg6p_addr (ic_msg (ib_normc (lf_c (b_w b)))))).
    { change (ic_msg (ib_normc (lf_c (b_w b)))) with (ic_msg (w_c (b_w b))). rewrite Lmsg in Zm |- *.
      rewrite (lf_msg_addr MSG_NULL (or_introl eq_refl)).
      eapply cell_agree_out; [exact HA1 | | lia | lia | exact Zm].
      pose proof (bx_d_ZS v C) as DZS. intros x Hx Hin. cbn [in_franges lf_F] in Hin. lia. }
    assert (HF1 : IBFIX v R1).
    { unfold IBFIX. rewrite !R1f by reflexivity. exact HF. }
    destruct (lf_call_post b I0 R1 M M1 u HM LF Hmd Hout Hnx63 Hhv31 Hhv Hlf B Hmsg HA1 HG1 HF1 R1a R1b R1d)
      as (R3 & M3 & Hms3 & HMF & HM3 & HF3 & HV3 & H10').
    exists R3, M3, pcb_disp.
    split; [exact (msteps_trans DPImg.psegs _ _ _ Hms1 Hms3)|].
    rewrite (back_step_len_fast b Hmd Hhv Hlf). unfold ib_arm_post. cbv beta iota.
    split; [exact HMF|]. split; [reflexivity|]. split; [exists I0; exact HM3|]. split; [exact HF3|].
    split; [exact HV3 | exact H10'].
  Qed.
End Arm.
End FXG.
