(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                (md5         ) with the patch list                          (11 patches). Revision 2 (third job). In the both image put is an exact frame cell (the draft                      bm_put : cell (FA + 328) 8 (W + put)), as it was in the 1.3.1 ASan edition. What changes against the 1.4 template: the numbers; the two put premises of ibmem_gen4 / ibmem_gen3; and THREE proof sites that open or build bm_put as an existential (ibmem_gen2, ibmem_sstore, the last bullet of ibmem_put), each given the form the 1.3.1-form edition                                                         has at its l.320, l.716-718 and l.804 (read beside the template with `diff -U0`: 14 hunks, all of them numbers or these sites; the aside is not copied and not Required). NO statement changes beyond the two premises: ibmem_gen2, ibmem_gen and ibmem_sstore already carry `ir_put (w_r w') = ir_put (w_r (b_w b))` in the 1.4 template. The lemma names ib_rd_f400 / ibmem_f400 / ib_rd_sw_f288 are kept (they are cited by name). *)
(* ZIB_A, A-CTX (g-residue,           ): IBMEM across the model's register-only changes and across any memory change
   that misses every range IBMEM reads (            's, ASan twin). ib_rd lists those ranges: the client ranges (the
   frame, `next`, the z_stream, the state, the ctx, the window, both inputs, the image's read-only part, the shadow
   base's two cells) and the shadow ranges of the shadow facts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IbMem6a () := KReplay.lz_vm "#$gVC<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr24J6BA7IbCtx6a4ibstI:!t#Z8ZlibSpec6zmodel<InflateState2iw00C9!t%Z7DslSpec8ZArmsGen7ib_instI!sxl8ib_outst00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option!w8^2E16MemRel7frangesI!z/v5ibctx00!t&xIBMEM!uyh9!s7$_outC!w815Logic3notI!s?72eq!x{/!wk:2!tp\3Lib3Mem7mem_inv!~rj3D6A6Segs6a8s6a_segsC>!whpMem6a3FXG3Mem9ib_rd_swo!wrf<disj_!zr&C;!u+h6StackA8stk_shz0!#6zv6bc_CSP!t%w7IB_CSTK!x2~m:ib_sfieldsC!#97w3w_s!y5f4cellC56Stdlib6ZArith6BinInt1Z3add!wHw5fa_of!t$xbc_sp!#9g=Z!#9BH1!#4U;3nat!sj/!sE71!#?twbc_W!ycy6ir_put!zh|r!xY{NF!u&y7ir_next!|pf5cells!tu}have!t+l6ZIface7arr_ge!y#z8ic_in!z-~_c!#?e73and00!#5C;2le!#3>?1!#@b8or0!#;G{NIN!|H|N!u'{INP!t%}!v-|CP!|StzlengthC!#8y;snd!#Ky;4bool!#N:-!sF3list00!t'=fstK!t'A2!uhs;arr_of_lis!#Iw:x!|;y5bc_ZP!#SVl9ibo_total!szrcalls!szm;ibo_stopped!s|m5ibo_h!wnyx_sp!#IKzSAVE!#8,=t!#Ff<pow!sC<6moduloK!|;k7InfBack3bs!#DXy5bx_Z!#7'w4bx_S!#F[zS!v&{C!v&|W!#4{zW!#=5yx!#=5|x!#@=|x_NF!u'xIB_NFR!t%w<fa_of_bounds!#4#<sub!#J9zs_mode!t+}las!#J?{s_wsize!t,~!#MMo!t,09is_window!#LNyLE!|ux:ib_codeptr!u/y:is_lenc!zT|;is_dist!t0}!u9&bits!u9~istbits!#t$x7!xR&00K!t-~tr01!}t}codes!#8_wibarr!t%x:roda_clea!|mm!#Dy+_w!s{wi!s{wo!#Iuwibframe!t&w8ibshadow!#aDe6mappe!#jsj3D6A8RtCellsA9rt_c!s0$!t+oCallee6a8!sS$winK!#Chv!#z:$!#L{w7RODA_LOC!$$6?;bv_unsigned!tT}HI!#{w78eq_ind_rK!#b@:2!#YE75False00!#w}i7S!{L$A7A_SHGOT!s}wVARC4!#G3%5Lists4List2In!#^$<prod!#~v=!sF%1!#wt~;ib_shz_rngs!v4r9!#3a$_of!#W#<of_nat!tGr4nshz!z/<!#uV<!#bW$1I!x4'9micromega:ZM!s1';!u9%!tt$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKi!#ee>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#{=<!v>%!t8J5!t8E3!wo<8B!uq&C!z@@CZ!sT$Checker_sound!{T9eq!{T?bool01!t:A=!t:0C!{6<4fi!tS:3and01!#?Fe>cell!s<%_out!w/E7!#Ahy_savedC8!#DnZPropExec4get!#~}{R0!#>T@7Z_to_bv!tNw9ib_fslots!#>R77f_equal!sC86!#>o$!#6V?1!s`89False_!zF5!#8/22K!{Y@!#8//2!~UD5Psatz06!sOK!tLO1!u}@3!#6mE!#5PE4!#R'x6STORED!t'y4TYPE!#\ryBAD!#c[<opp!w<F6!#@_q3SHB!#AZrshz!#H+r3shz!#3VwIB_LENFIX!#WdwIB_DIST!t,z8IB_ORDER!#=99x!#P&k3D6A8!wQ%E1:shz0!sM%!#7'8and_ind!#7'8or!sB$!tfv9shz!te&!w3qLib6a?!#K9'_rang!t2p6IbRt6a?!#W2'!u=u!t1&=!sR$win_grow!#Od~8!$Mf&!{`w6bm_ctx!$Jj~:ibmem_gen4!t5~m7!vE%g!#i,x=i!s3%_state00!vO~!vO-3!#;';>pow_pos_nonneg!#Z>74True!$>p=:pow!sf&!#JS59SatDivModCZ_mod!sP&!sW'!{W~8sf!}m&!|d~8!w'%sf!|d{put!#JVxm_zs".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Mem.
  Variable v : ibcv.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NIN := (bc_NIN v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation NN := (bc_NN v). Local Abbreviation NF := (bc_NF v).
  Local Abbreviation FA := (fa_of (bc_sp v)).

  (** ret is no memory *)
  Lemma ibmem_ret : forall (w : iw) (i : ZArmsGen.ib_inst) (o : ZArmsGen.ib_outst) (I0 : Z) (M : word -> option byte)
                           (rc : Z),
    IBMEM v (mkB w i o) I0 M -> IBMEM v (mkB (set_ret w rc) i o) I0 M.
  Proof.
    intros w i o I0 M rc HM. destruct HM.
    constructor; cbn [b_w b_i b_o set_ret w_s w_c w_r wset_r irset_ret ir_next ir_have ir_put] in *; assumption.
  Qed.

  (** the ranges IBMEM reads *)
  Definition ib_shz_rngs : list (Z * Z) :=
    [(S, 7176); (ZP, 112); (CP, 48); (W, WN); (INP, INN); (NIN, NN); (IB_LENFIX, 2048); (IB_DISTFIX, 128);
     (IB_ORDER, 38)].
  (* r5: the frame without left's slot [FA + 376, FA + 408): IBMEM reads no byte of it (the arms store left there) *)
  Definition ib_rd (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 376) \/ (FA + 384 <= a /\ a + n <= sp)) \/ (NF + 32 <= a /\ a + n <= NF + 40)
    \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (CP <= a /\ a + n <= CP + 48) \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (* the same without `next`'s slot (its disjunct is False, so the others keep their places) *)
  Definition ib_rd_nx (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 376) \/ (FA + 384 <= a /\ a + n <= sp)) \/ False \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (CP <= a /\ a + n <= CP + 48) \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (* the same without the ctx's in_n and served cells either (CP + 8 .. CP + 16): in() writes served *)
  Definition ib_rd_g (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 376) \/ (FA + 384 <= a /\ a + n <= sp)) \/ False \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ ((CP <= a /\ a + n <= CP + 8) \/ (CP + 16 <= a /\ a + n <= CP + 48))
    \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (** the state block's and the window's part of IBMEM, for a model state s: what an arm that writes state fields
      restates *)
  Definition ib_sfields (s : inflate_state) (M : word -> option byte) : Prop :=
    cell s6a_segs M (S + 8) 4 (is_mode s) /\ cell s6a_segs M (S + 12) 4 (is_last s)
    /\ cell s6a_segs M (S + 72) 4 (is_wsize s) /\ cell s6a_segs M (S + 76) 4 (is_whave s)
    /\ cell s6a_segs M (S + 88) 8 W /\ cells s6a_segs M W 1 1 WN (arr_get (is_window s))
    /\ (is_mode s = LEN ->
          cell s6a_segs M (S + 120) 8 (ib_codeptr v (is_lencode s))
          /\ cell s6a_segs M (S + 128) 8 (ib_codeptr v (is_distcode s))
          /\ cell s6a_segs M (S + 136) 4 (is_lenbits s) /\ cell s6a_segs M (S + 140) 4 (is_distbits s)
          /\ (forall o, is_lencode s = CDyn o -> cells s6a_segs M (S + 1384) 4 4 1444 (arr_get (is_codes s))))
    /\ ibarrs v s M.

  Lemma ibmem_sf : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> ib_sfields (w_s (b_w b)) M.
  Proof.
    intros b I0 M HM. unfold ib_sfields.
    split; [exact (bm_mode _ _ _ _ HM)|]. split; [exact (bm_last _ _ _ _ HM)|].
    split; [exact (bm_wsize _ _ _ _ HM)|]. split; [exact (bm_whave _ _ _ _ HM)|].
    split; [exact (bm_window _ _ _ _ HM)|]. split; [exact (bm_win _ _ _ _ HM)|].
    split; [exact (bm_tabs _ _ _ _ HM) | exact (bm_arrs _ _ _ _ HM)].
  Qed.

  (* the same without the state block and the window (an ib_sfields fact states those) and without strm->msg (only
     its existence is kept): of the z_stream only the state pointer's cell *)
  (* r5: and without put's slot either: ibmem_gen3 takes put's cell for the new state. zlib 1.4 (unit-d           ):
     put's slot is [FA + 328, FA + 336) (IbCtx6a's bm_put); at 1.3.1 it was [FA + 288, FA + 328) *)
  Definition ib_rd_sw (a n : Z) : Prop :=
    (((FA <= a /\ a + n <= FA + 328) \/ (FA + 336 <= a /\ a + n <= FA + 376)) \/ (FA + 384 <= a /\ a + n <= sp))
    \/ False \/ (ZP + 56 <= a /\ a + n <= ZP + 64)
    \/ False \/ ((CP <= a /\ a + n <= CP + 8) \/ (CP + 16 <= a /\ a + n <= CP + 48))
    \/ False
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (* r5b: ib_rd_sw without out()'s ctx cells [CP + 16, CP + 48) either (the CP disjunct's second half is False) *)
  Definition ib_rd_swo (a n : Z) : Prop :=
    (((FA <= a /\ a + n <= FA + 328) \/ (FA + 336 <= a /\ a + n <= FA + 376)) \/ (FA + 384 <= a /\ a + n <= sp))
    \/ False \/ (ZP + 56 <= a /\ a + n <= ZP + 64)
    \/ False \/ ((CP <= a /\ a + n <= CP + 8) \/ False)
    \/ False
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (** r5b, the most general core: ibmem_gen3 for a new out() state o' too, with its ctx cells (out()'s run) *)
  Lemma ibmem_gen4 : forall (b : ibst) (w' : iw) (i' : ZArmsGen.ib_inst) (o' : ZArmsGen.ib_outst) (I0 I0' : Z)
                            (M M' : word -> option byte) (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_swo a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    ib_sfields (w_s w') M' -> cell s6a_segs M' (FA + 328) 8 (W + ir_put (w_r w')) ->
    cell s6a_segs M' (NF + 32) 8 (I0' + ir_next (w_r w')) ->
    cells s6a_segs M' (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    (0 <= ir_have (w_r w')
     /\ (ir_have (w_r w') = 0
         \/ (NIN <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= NIN + NN)
         \/ (INP <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= INP + INN))) ->
    cell s6a_segs M' (CP + 8) 4 (zlength (snd i')) -> cell s6a_segs M' (CP + 12) 4 (if fst i' then 1 else 0) ->
    (fst i' = false -> zlength (snd i') = INN /\ cells s6a_segs M' INP 1 1 INN (arr_get (arr_of_list (snd i')))) ->
    (exists ma, cell s6a_segs M' (ZP + 48) 8 ma) ->
    cell s6a_segs M' (CP + 16) 8 (ZArmsGen.ibo_total o') -> cell s6a_segs M' (CP + 24) 8 (ZArmsGen.ibo_calls o') ->
    cell s6a_segs M' (CP + 32) 4 (ZArmsGen.ibo_stopped o') -> cell s6a_segs M' (CP + 40) 8 (ZArmsGen.ibo_h o') ->
    IBMEM v (mkB w' i' o') I0' M'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbMem6a ()) [] "#>%ep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000g001Ig002dS10g0046S11g005KS12Q12g005iS13g006LS14g006jS15Q!s%1g007OS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g0084Q13Q14Q18!sY%>O1S1?pB1000S1@Q1@g008Vg009ap,1vO1g00;=S1Ap,1vf9f5f3O4g00<Yf2f4f3O3Q!t$$=fS1Bg00>?S1CQ1?f6f0!sc$>YS1DQ!t7%EO3O1Q1BQ!sI'1O1Q!s<%!tQ%i201xpB1120g00?;S1Fg00@DS1Gf5O2Q!v:'A_f1f0O2g00CES1Hf8f2f1O3!sl'11n!sl$1i221a!s1$2g00DUS1IQ1Gf7g00ElS1J!uZ+GGS1K!uP$Hcg00JJS1Lf>O1f8!t4$KdS1MQ1Gf9g00LlS1Ng00MIg00NcS1O!sm%O1S1Pg00P=S1Q!wj/P[S1R!s7'!s/%!wy&SO1S1TO1S1UO1!s$'S1VO2S1Wg00Q@S1XQ!s%7g00Q_S1Y!sW%ZO1S1[O1S1\!sl,]Q!tu$R>S1^!u_+SWS1_g00U4S1`f?!sR$2O5Q!uU%:!sY%VNS1!xn&Q1QQ!ya%bO2S1cQ!s}$f<g00WhS1dQ1`f@!sl'g00YFS1eQ1Gf;Q1Nf=Q!sH%A!sH%!ss$6O1!u9$Y!t^$ZOS1f!sI+!xM%[mS1g!s1%]ES1hg00^dS1ifB!sJ%N!s|&!s5$S1jf0O2O3i231jpB0123O7g00`>S1kg00`YS1lg00a5S1mQ!t;%!s`&n!xK$aSS1o!zR$2Q1nQ1mO3Q1oQ1kQ!s^%mS1p!v''Nf>Q1jO2S1qO2Q1l!t[$qQ1nO2S1r!s4$p!w2+cHS1s!y2&2S1tO2O2!s}+dbS1u!s}'!ss'!sh%u!sh+f=S1v!sh,wO2!s$'!ww&=!ww%gXS1x!ww-!~d$yO2S1zQ1\g00i2S1{!vq%jJS1|g00jgS1}g00kGS1~Q12O1fBO3!x{->!t[$!s}/!{$+!z}%20O1S2!s0$2O2S23Q1\Q1}!t5%kgS24!s4$!t'&CO3!xn,mn010!s#$20000O5!wF$}Q!sY1DO3g00lDS25O3!vX$!wk%{!s+$|!sQ/EO3S26O2Q!vN+3Q!zG%@!vo+!z=3!sR+Q!z,'ldS27Q26!{5$7O2!#3W$g00n@S28!#4-$!v<&A!w@%nZS29!vA3!v2%:O1S2;O1S2<O2S2=Q1]f0O5i242ma!zg$4O!st/!w219O1S2>O2S2?Q1]g0104S2@fEO1!wg+B!s[3!tA%AO2S2B!s[%1HS2CfF!s[-C!s[1bO2S2D!y;$12\S2EfG!sS-D!xq7UO1S2FO1S2GO2S2H!t8%42S2IfHO1O5g015Bp,1vfC!{W'!sn$N!y[-!s%AR!#5~&!s/%R!uP&J!#5{+!s$=S2Kg016\S2LO2!uW$Q!#7H'2S2MQ1kg0188S2N!s?+g018TS2O!to'!{F&P!s6$R!s%1!sB&QO1S2RO1S2SO1S2T!t+%UO2S2V!zi+g0191S2W!t7+Q2>O2Q1mO3S2X!v6$!s?+OQ!t>3!t#$YO1S2ZO1S2[!t1%\O2S2]O2S2^O2S2_!w%%2MQ2_Q!#=>$g019QS2`Q10Q11fMfLfKO5fIfGO4f0!sQ'kQ2VQ2^!sZ&Q!sU+QfPfOO5fMfK!sU%!sL%kQ2XQ2]!sU4UfTfSO5fQfO!sU%XQ2]g01:h!xp$P!tm&NQ1mQ!|8'O2S2a!s='NQ!|O5!s%%!w&%bO1S2cO1S2dO1S2eO1S2fO2S2gQ!w5%h!~u&2W!sp-y!w,+iO2S2j!tU&aQ2j!u94ZfYfXO5fVfT!u9%!sL%kQ2hQ2i!sU4^f]f\O5fZfX!sU%hQ2ig01<!{Z%Y!uh-g01=[S2k!um,l!um-k!um7!#>g&!u_%mO1S2n!{C/oO2S2p!uq&q!uq-k!yx5rO2S2s!t^&lQ2s!uB4cfbfaO5f_f]!uB%!sL%kQ2qQ2r!sU4gfffeO5fcfa!sU%qQ2rg01?4!uq$b!x[/!#3=&O2S2t!ul,!#3T'!#5l$u!u@&v!u@,!#3v+!x3,wO2S2x!t,&tQ2x!ti4lfkfjO5fhff!ti%!sL%kQ2vQ2w!sU4pfofnO5flfj!sU%vQ2wg01@N!u@$k!u@0^!u@,y!u@-!#B4'1AgS2z!sK,{!uK&|!{a-!sE-}Q2N!s7+!~W,!#3O$~O2S30O2S31O2S32O2S33!t\&yQ33!u@4uftfsO5fqfo!u@%!sL%kQ2|Q32!sU4yfxfwO5fufs!sU%|Q32g01C!#IY$t!uo0u!u'+34!s='w!uS%35Q!#8$%m!#<b+2S36!sK$!#<G&!u@%7O2S38O2S39!t,%34Q39!ti4~f}f|O5fzfx!ti$!sL&kQ35Q38!sU3p+01Cp+01Bp+01AO5f~f|!s^%5Q38g01D\!uI$}O2!ty-p!ty,:!uI't!uI&;!sN$!sQ+!#CB+3<!sN$s!uL0=O2S3>!vI'!sS-?!s:'!t:+!#Mx%3@O2S3AO2S3B!v#&:Q3B!uP7Hp+01Gp+01FO5p+01D!ua$!uV%!s[%kQ3;Q3A!sd7Lp+01Kp+01J!sd%!su$F!sd%!s[%kQ3>Q3@!sd7Pp+01Op+01N!sd%!su$J!sd%>Q3@g01F7p,1v!t5$!v}+2KQ!#JU&O2S3CQ!#>9+!#P\'1GQS3DO2S3EQ2\O2S3F!~X-!#K;'b!~X'3GO2S3H!vL&CQ3H!u$7Up+01Tp+01S!u$%Q!u9$!u$%!s[%kQ3FQ3G!sd7Yp+01Xp+01W!sd%!su$S!sd%FQ3Gg01H!#=A+O1!y=+g01JMS3IQ3I!#=`,LO2S3JQ2~O2Q1PO!#IQ$PQ3JO!~+$K!ug-P!ua/L!u\&KQ3L!tv7^p+01]p+01\!tv%Z!u/$!tv%!s[%k!#C?$p+01[!#9Z0yO2S3M!#Co$JjS3NQ!xE%aO1O1S3OO5!sd>2!u/$P!sd%LHS3Q!sd/!sa@!#:{27O1S3RO1S3SO1S3TO1S3UO1S3VO2S3W!t1%MfS3X!t1VRQ!t%%YO1S3ZO1S3!#Ak$3\!s~%OES3]!u1X2!sy$^!vK%_!s{%`Q1]!#8k+!sp%e!sp,^!sm-!#K<-!#8H'!#K<%1PdS3a!td02O7Q!#Dr&Q3Og01RDS3b!#Ls%!t|'\!t|=R!tw%cO1S3dO1S3eO2S3f!#Hy$S^S3gp!#DW$U=S3h!tJ&b!tJ&5!t4E;O1S3iO1S3jO2S3kQ1]Q!sz+V^S3l!szU!y9+8O1S3mO1S3n!u=%oO1S3pO2S3q!x6%X@S3r!t00!t-IRQ!s~%sO1S3tO1S3u!x9%v!s~%YaS3w!s~32Q1Cg01[CS3xQ!vK+cO1O1g01\cS3yf0!#Q#+p+01^!#CfB!#IW$!{c$z!uZ%{O!#L2+2S3|!s\$!|;$}Q1\!u:0!uC,!zN$O1S3~!sb'S40!yn+^CS41!t}&d!wN&7!#^b&51opB1125!#VP&!#RJ&1_bS42p,1v!zQ,!{8$O3!#V}+O2!#4O6b!sU$p+01`!#4O$^!wS$O4p+01R!we,]Q3MQ1\Q!#43'c!x26^Q3P!sK$Q!u90!sK4W!sK$X!sKA\!sK$]!sKA!~-?^!~-KQ!~%+!w9+!~%-N!sB/Q!~04_Q!}Z$!|Y&!z',eO!|T7_Q!}//Q!}&+!sT<q!u|$r!sM0!sK4v!sK$w!sK32Q1CQ!{g/f!z,%3Q!{e5aQ3|Q!zv%!zM'Q!zH+g!zH1!zC7Q!z>0d!z>%^!z>3!u,1!yB1!uR:!yB1!sK:!yB1!sK:!yB?_!yBUe!yB>e!yB9`!yB143!x`4`!y6:f!y68`!y63f!up6`!y63f!y6<!xV$!y36b!y3?h!y3Se!y3%_!y3/!#4I6f!sS$p!ye$5p!#4Z&`O4f0!uT,a!y]3g!uy6b!y]3h!sK9!y]1!sK:!y]?b!y]Uh!y]>h!y]9c!#3y9i!y;8c!yi:!sT<!yi1i!u|6c!yi3i!yi<jO1O1S44!yl6e!yl?k!ylSh!yl%b!yl1!u'1!xs1!uP:!xs1!sK:!xs?c!xsUi!xs>i!xs9d!#3R14!x94d!xg:j!xg8d!xg3j!up6d!xg3j!xg<!x/$!xd6f!xd?l!xdSi!xd%c!xd,!#3P6j!sQ$p!y<$5p!#3a&d!#3P0e!y63k!uw6f!y63l!sK9!y6?f!y6Ul!y6>l!y69g!#3'9m!xl8g!yB:!sT<!yB1m!u|6g!yB3m!yB<!#JR$45!yE6i!yE?o!yESl!yE%f!yE/!u%1!xL1!uN:!xL?g!xLUm!xL>m!xL9h!~\25!wj4h!x@:n!x@8h!x@3n!up6h!x@3n!x@<!w`$!x=6j!x=>20!x=Sm!x=%g!x='!~Z7n!sO$p!xk$!~Z$!~k$h!~Z1i!xg3o!uu6j!xgAj!xgT!ug,!xg5!sB%!xg5k!~5921!xE8k!xs9!sT=!xs0!sM&!sK4!xs0!sK,!xs322O!~5$6!xv6m!xv?3!xvR20!xv%j!xv,!u#1!w}?k!w}U1!w}>1!w}9l!}f26!wC4l!wq:2!wq8l!wq32!wq6l!wq32!wq<3!}f:n!wn?4!wnS1!wn%k!wn%!}d622!sM$!xB%!}d$!}u$l!}d1m!x@An!x@U4!x@>4!x@9o!}?:5!wv8o!xL:!sT<!xL15!xL6o!xL35!xL<!$%6$47!xO521!xO?7!xOS4!xO%n!xO'!w\-o!w\U5!w\>5!w\820!|v27!vz320!wP:6!wP720!wP36!wP520!wP36!wP<7!|v922!wM?8!wMS5!wM%oO3!|t96!sK$!ww%!s,$!},$0!|t%!y0,!wwT7!ww>8!ww93!|U:9!wU83!x':!sT<!x'19!x'63!x'39!x'<:!|U%8!x-65!x-?;!x-S8!x-$22!x-%!vi49!vi94!{b28!v/44!v]::!v]84!v]3:!v]64!v]3:!v]<;!{b:6!vZ?<!vZS9!vZ%3O3!{`7:!sI$p!w&$!{`$!{q$4!{`%!w+1;!w+96!zo:<!vb86!w8:!sT<!w81<!w866!w83<!w8<=!w8:8!w8?>!w8S<!w8%6!w8+!sl$p!w4'!$+46!sE%=!sd%5!sQ,O4p+024g01a=S4!wn$TO1!ur,U!#nD-g01b\S4:!s|,[O3!v&'!sX'V!#aV-Q!sS/\!sS5W!#UY-!sS0]!sS5X!#JR-!sS0^!sS5Y!#@A5!wT'Z!#6gP!t90`O!#GS'!sw,[Q1N!u'$!$MK$!sW0aO3O1S4;O!$NZ5Q1fQ4;O1!y`$!t?$1hQ1i!sf0bO3S4!z0$Q!$NS&Q!s6%S4=!$NT$!$NO&!ut,\Q!$PT&!v=$Q4=!{a%!sF']Q1W!sF%!v%-_!u13c!ub+!{w%!$1h$f!sM3d!uX%>O1S4?O2Q!$OO'4?!$OO0Q!$OJ,!vj$Q1dQ4>O1O2S4@O!$OR&4@Q4?O2S4AQ!$O6-!$K%+!sR'4AQ!$Nm0!}k-_!$;%,]!$6c+5!sK3zQ1\!$L[6g01d1S4B!u],eO3S4CO!#mY32_Q!$NT,!$Mt0Q4!$NPB!sn1?Q1]Q2@g01eFS4D!tK2E!u762B!sY$CQ!sD9DQ1\Q2E!sD+!sA-H!s_$I!sA&!ve,O2!x,$!$P61Q!v%/fO3O3Q!$P?C!sZ0gO3O3S4FO!$PM4p+02a!$PPJQ27Q4F!}8%!#5u'1kQ!$PI0p+02bQ!$Ov'!$Op0!t>&!$G;02dO1S4GO2S4!v8%!$E#&5!v/&!#:H%!{a0h!|0%!#:S4!#mH6!s`0i!|C%I!#:35!#mV4!sM;!#:Z&!sF$!sD4!#:S&!sD'!#:L/!t[0jO!#QE92!#mI;!sf0kO!#V@Eg01f[S4Jp!#:O%cO2g01h7S4K!s9'd!s9$iTS4L!tK%1P!$8D/1PO2S4MO3Q!sG%f!$:l+3D!s<+g!xF,2f!s<+h!$6h,o!s<+i!#5V+!$Dl'!sB'j!$Gn/!s<'k!t`$!$c\%Q1KO2S4NQ1KO3!#=;+!v;/32O3!#=F$lO3g01j^S4Op+02mO1Q1F!w-&nO2!$S:$l<S4Pp+02o!th8!$De+!$D=+4QQ!sY$30!|R-!|q+!|0&3?!sK,!#7+'s!sK1O2O2S4Rg01mYp!#?#135p+034p+033O5S4Sp+031!tw&=!#7H$g01o5g020QS4TQ1<f0O2S4UO2Q2NQ4Ug021;O2O2g022WQ1?!v<$!$ho$?!|q$?f0Q1E!#:o%5fM!$hP$!t8$f!#Wq$2mf!zp%Q!t0%!uv$V!#39&g0235S4WQ1o!#9k,PQ4V!#9S+!sS+O2S4XQ1W!#9X-NQ1!$Uv$!$3Q'5Q3zO1S4!$g'$4Z!s,%[O2S4\!s~+4X!sa62[!{z$!sV$]O2S4^!#:E,!t:72;O1S4_O1S4`!s]%aO2S4b!t50!$Y\'!sq%og023OS4c!uf,4H!tf2!$UQ/!t2$dO2S4e!x]%fQ1oQ!sf&!vQ+!{^'!so/z!t@$4cO2S4g!s[-!#=21!sX-w!t0%h!#>?5!sM/t!sM%i!sM-m!sG/2K!sG%j!sG'!#?C$Vg023lS4kO3!#9y&!#9/&yO3S4l!v>$!sW25CS4mO3Q!sD'!#9+'!#95+kg026ZS4ng0271S4o!s?%O2S4pg027QS4q!s9%!z]$4S4rg0281S4sO3S4!$T5'm!{e%u!tP-!zq$3!{g$9YS4vf1!~3%!u4/g02;2S4wg02;RS4x!{j%O1S4y!#eD&i263len!|4$6O2i271P!s3$7O!#Qt,4VQ4vQ1cO1S4z!vB5!{k&!#qN'S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2Q4WQ4cQ53!s/$fQ5!s8+1!s/$gQ50!s8&4~!s/$hQ4}!s/$iQ4|g02<fS54Q4jQ4!$jL$2=@S55g02=`S5!tj$~Q5!v$%>LS57!w0$O2S58g02>jS59!#C$%2?HS5:g02?lS5;!s;'@WS5<g02A6S5=Q5=g02AVS5>g02B6S5?Q!sQ&Q5<Q!sG$Q!sB%ZS5@!sB:C>S5A!tz%CiS5B!vg'5!s%<3iO1S5CO1S5D!~&$5E!~l'!s5%F!xt$DLS5Gg02E3S5H!s|$6O2S5IO4g02EVS5JO7Q!te9Q!t`$Q5Ig02F6S5KQ!tfG!s%,!$eE,2!t`$LO1S5M!tt/!s$5S5NO2O4Q5JO7O7Q1DQ5=O1Q!vs9!u/B!t|%mO2S5OQ5GQ5I!t#&S5P!sa@g02F]S5Q!uu%!um-!$mi$3S5R!sv$!s>$2KO2S5S!u&+O8g02G!t+->O2S5Tg02Gbf0f2g02HTS5UQ1}g02HnS5V!#D-%}g02INf0f2O2Q5VO3dg02J:!u<%f1O3O4S5Wi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!}u$;!sr$kQ1lQ5Ff0O2Q2Nf0Q!w:$!#9,'m!{r%!$iO$Nf!~$,2S5Y!#6&%!#Bc,;f0!#3~%!}w$Zf1O2i2<7__arith!tT$<O3!s$3Q4V!v}$5Q!}H/Q58Q!}4&!xbYI!xW2[!sVEKQ5R!z0,5TQ5W!vz%!vn%!ve%!v]2f0f0O2S5\!v_%1!s'$!y7+!v?%!v9%5ZO1!uz&5O2O6i2=2Hx!su$=!s+$0Q!#Xd$oO1e!s1-p+01B!#H<+o!#Xu-!#D+'Q4SO3S5]O1S5^O1S5_O5ef}!s]0!#Xz&5^O1O5efy!sD0!#Xk&!sD'u!sD0!#X\&!sD'q!sD0!#XM1efm!#IM+!#m2O!t,$2O7ep+02c!sk0Np+031!#W<%!u_%`!zI%a!t#41fQ5`O1S5b!wn$!#X=5!#EF/6!#EK+O5S5cO3S5!$IH$!#XU'!s6%!#XR0!ts$d!v#/!#XX$5aO5!sB$e!sB0!#XT6!u9%!sU&b!#?y+5bO!#X',5b!#X':5aO!#ED&5a!s\$S5e!#Wq9!sR'5e!#Wq/e!sN$!tv&30!#Wr9S5f!sN3!#Wu:!#T9-36O3S5g!#Wp430!#Wp=5g!#WpK30!#Wp'Q!#Wk,!tF%h!#Qa230!#Wk+!sD9!#Wk&!sD'!sA-!#Wk&!sA%!v_,Q1kQ!v<M!z%$!v-Q!sY&!v0U!{8%!uz=!sF<!u|&!sF-!u~5!sC+!v$,O2f@!sQ,2!#^UE33!y^J9O3S5i!vV63!y^?i!vTM3!y^9!tF$j!u,6!y^,!sD8!y^+j!v^13!y^-j!v\1g02JYS5!v;1!v``p+038!vR%S5l!vUK!s\&!vW>S5m!vZ:p+037!#36$n!vO:!sI-o!vT:!sI-p!vY7!sF-qO2S5rO2S5sO2S5tO2S5u!vj$K4S5v!zI'p!#VO'!vq8p+02op+02!#QF-wQ1]O1S5wQ!#U<4!${S+!#6|%!s]+5wO2S5x!#UC04\!sX25xQ!#TR14b!sI5!#T03Q!#T'1!s{5!#Sp$5y!#Sp>!t65z!s\%z!#Sy$5{!#Sy;!sa5w!ti'1!#:80!sP5t!sP2m!sJ5!#E%$!#SQ/!wV,!#T'+5w!#S~$5|!sS<mO3Q!sE'!#T#6Q!#SC$!#S9-!sc,!#S305wQ4!t<$}!wN%!#Rj&!#Re4!sh,z!tz0!#R^&S5~!~M,!s$%S60O2S61O2S6!s5$!#RU+63Q4WQ5yQ6!s8+1Q54Q5{Q60!s/$z!wk$!#GaW!#G4B!#L`1yO2S64O3S65Q5GQ65!#GMP5\!|5%f0!sq&6Q66O!#GC-!xy+!#GI%Q5ze!#JE1!u_B:!#JBUOQ5K!#JB,6!#Pu,PO8!uQAS6!yd$4uQ5X!#Ls-S69!uF-p+02<O2!uK&!u9v!wo12<O2S6:O3Q5Kg02LFS6!wJ$!sD&PO2S6<Q14Q2T!zO$6=!ur&!uo,!t<?!xl&!sy$6<Q1<O3S6>!xz'8!xzE2N!xt%2<O2Q2U!~W%!#Pi$yO2!%/b%4dO2S6?!#Pj3!vr/8!vr,lQ5xQ6?O2ef1O<Q5kQ5lQ5u!#HO$5kQ5mQ5t!#Hy$5kQ5nQ5sp+02a!s4$oQ5rp+02`!s4$pQ5qp+02_p+02^O4!s$,i2>2_H!u?$>i2?2C0!s2$?!#^q$n201100001012!#;r%!#:z-2o!#6|,!#xq;o!#ABE!#ON$6@!#xj5o!#A@=6@O3S6A!#ACI2o!#AC4!tG&B!u+6!#AA'!sD9!#AA&!sD'!sA-!#AA&!sA%!#5n-e!wM$!#X[$Q6A!#xOMQ5cO3O3S6CO!#xM7!#ny/!#PF2!#xM36CO!#xM/eQ!#xN631!#xN4S6D!sF,0Q!#x82S6EQ1kQ6DQ6EO2f>!s{63!#yK=33!sx6FQ5!tk74!sn66Fp+02bQ!#AY7!t$1p!#AS+4HQ!#AE74H!~$'!sI%O2S6G!#A93!sL'6G!#A35!sC-!#A,C!so/!#A#$6H!#A#>!t&/!#mq+!#@s;!sU/!#@m:!sJ/!#@g4!sD-!#@a54H!#@[$!#@M34H!#@GW4H!#@A+!#@3D4H!#@,$!#?r4!vh%IO2S6J!#?l+JQ54Q6HQ6IQ!#`4u!#:]04GO2O3S6KQ5GQ6K!#::&!siF6KQ!#@-$LQ5G!s}4dO2S6MO3S6N!#`nR!#:N$4GO2S6OQ6OO!{O'6O!%Eg%!sF$!t0$PO!#@a-!%LL'!#@a&6He!#@[`6!#==I!#i[$!v^+!#=/F4u!zy&1Nf1!ue&Q!#<p3!uI'p+02N!#@d~!#@d1fO2S6RO3Q5KQ!#@AR!y#$!#@3Xf!#@3/Q6Q!x`%!#@%5!v7/J!#@%-6G!#@%%0O<O4i2@3C56!t9$@!#?3$!#?#'0!#?#6!#7s40!$30>o!#8c3O2efi!#KQ&_!$2[330!$2[65dO1S6SO1!#]<5!$2N2!sM;!$2N&!sF$!sD4!$2N&!sD'!$2N8!#e{/7p!#f$'O5!$2c:32!$2cC!s{08!t$,!s{'!$2x@!#d\$!wY$4nQ4pQ4rg02LiO3S6T!#=4-1NQ3Jf1O2S6UQ1]!#p#$g02NFS6Vg02OMS6W!wl%g02PgS6XQ14!%['$6Yf!#75'ZO5!t\/i2A1r!s1$A!tU5QM!xe&3S6[!t[21Pf!sv$\Q1]f1!s{'i2B1c!su$B!t-%Q!$5K'30O2f<!t3&!uR/5Q!uH%!ti3!td0!tN/6Q!tD2!t?/S6]Q5k!t566!t5A6]!sZ+f4f!$%V$3!sd,7!sd-Q1oQ1C!vD$!$&+%!$$%/!#zE03!wG$^!#y~,6_O4S6`!sc+f3f2O4S6a!#kX%!t$2y!#{]2!ss%S6bO1S6c!s2%dO4S6eQ!sj;Q!%F6$6f!to33TO1S6g!tj,hO4S6i!so?!uF$j!so03UO1S6kO1S6l!sm%mO4S6n!sm?YO1S6o!t^4s!vG/pO4S6q!sl>1!tG$r!sl,3uO1S6!sk$S6tO4S6u!tS?zO1S6v!tS4!%^O-6wO4S6x!sl?^O1S6!wm-3o!sb'zO4S6{!sb>2ZO1S6|!yN619O1S6}!tX/~O4S70!st;2A!y?4!sd/71O4S72!tZ>5LO1S73!tZ4:!sl/4O4S75!wY?!s[$20O1S76O1S77O1S78!t/$DO1S79O4S7:!sh?RQ!s`%;O1S7<!t^02T!tY,=O4S7>!so%4c!#ES6O!#J0+7=f3O2Q1lf3Q6_O2O2f1!tJ&!}A/4f3O4S7?O3g02RkS7@Q4pQ12!tr$!$5d%Q12f0f0i2C1pi2D1zn200112C00012012D12Di2E1epB012ES7A!t205f!vc$Bf0O6!#<8%6_f4O3Q!t<=1!t27!t,'C!t,06f5O4S7Df1!t,+!#4L%f6O!$5a1f7!s8+6_f7!ul$SHS7E!s8%!sP$!v]'0!v]%0!v]&!tK$5S7F!#C22g02SdS7G!#Aw%!#IC^BQ12Q7=O2S7H!$/=+6_O2S7!#_K'7J!slA7IQ5GQ!sV+!#Hw<!ua+!t0&KQ1lQ6_!yE'0!#Bc$f8f0O6i2F1!#Z\$F!#BU%0!#He%F!s0,i2G3Hi!$:J$Gf0O1!{V,6eQ7?!{g/6i!s73n!s73q!s73u!s73x!s73{!s7270!s732!s735!s73:!s73>!s7%!}%?!u]/B!u]3B!u]3B!u]3B!u]3B!u]3B!u]3B!u]3B!u]3B!u]3B!u]3B!u]3B!u]>!|#,5!|#%5!y?+!us-D!~4/7AQ6e!}_,7f6O4S7L!~f/d!}Z$!sX,C!sX08f7O4S7M!~9/yf8O!~4+yf9!s3+6d!s3$!~&&dQ!}`5Q!}[g!}P0dO2S7N!#SmG7N!}MUd!#XT%d!}J3:f0O6!}EC!}>8i!wj%!zN0D!zN3D!zN3D!zN3D!zN3D!zN3D!zN3D!zN3D!zN3D!zN3D!zN@!uJ/L!uJ3L!uJ3L!uJ3L!uJ3L!uJ3L!uJ3L!uJ3L!uJ3L!uJ3L!uJ3L!uJ<!|p,7!|p%7!|p4iQ7M!|p3i!|>,9f8O4S7O!|p/h!|>$!|p0!sX-:f9O4S7P!|p-6ff:O!|c+ff;!s3,h!s3$!|p&h!|p~!|p,hO2S7Q!|pIQ!|pUh!|p&h!|p3<!|p\n!wj%!z;0M!z;3M!z;3M!z;3M!z;3M!z;3M!z;3M!z;3M!z;3M!z;>!u7/O!u73O!u73O!u73O!u73O!u73O!u73O!u73O!u73O!u73O!u7:!|J,9!|J%9!|J4nQ7P!|J3n!{p,;f:O4S7R!|J/m!{p$!|J0!sX-<f;O4S7S!|J/jf<O!|=+jf=!s3,m!s3$!|J&m!|J~!|J,mO2S7T!|JIT!|JUm!|J&m!|J3>!|J\q!wj%!z$0P!z$3P!z$3P!z$3P!z$3P!z$3P!z$3P!z$3P!z$<!t|/R!t|3R!t|3R!t|3R!t|3R!t|3R!t|3R!t|3R!t|3R!t|8!{|,;!{|%;!{|4qQ7S!{|3q!{J,=f<O4S7U!{|/p!{J$!{|0!sX->f=O4S7V!{|/of>O!{o+of?!s3,p!s3$!{|&p!{|~!{|,pO2S7W!{|IW!{|Up!{|&p!{|3@!{|\u!wj%!ym0S!ym3S!ym3S!ym3S!ym3S!ym3S!ym3S!ym:!ti/U!ti3U!ti3U!ti3U!ti3U!ti3U!ti3U!ti3U!ti6!{V,=!{V%=!{V4uQ7V!{V3u!z|,?f>O4S7X!{V/t!z|$!{V0!sX-@f?O4S7Y!{V/rf@!{I,rfA!s3,t!s3$!{V&t!{V~!{V,tO2S7Z!{VIZ!{VUt!{V&t!{V3B!{V\x!wj%!yZ0V!yZ3V!yZ3V!yZ3V!yZ3V!yZ3V!yZ8!tV/X!tV3X!tV3X!tV3X!tV3X!tV3X!tV3X!tV4!{0,?!{0%?!{04xQ7Y!{03x!zV,Af@O4S7[!{0/w!zV$!{00!sX-BfAO4S7\!{0/vfB!z{,v!&V2$!sr'C!{0,w!{0~!{0,wO2S7]!{0I]!{0Uw!{0&w!{03D!{0\{!wj%!yG0Y!yG3Y!yG3Y!yG3Y!yG3Y!yG6!tC/[!tC3[!tC3[!tC3[!tC3[!tC3[!tC2!zb,A!zb%A!zb4{Q7\!zb3{!z0,CfBO4S7^!zb/z!z0$!zb0!sX-DfCO4S7_!zb/yfD!zU,yfE!s3,z!s3$!zb&z!zb~!zb,zO2S7`!zbI`!zbUz!zb&z!zb3F!zb[70!wj%!y40\!y43\!y43\!y43\!y44!t0/^!t03^!t03^!t03^!t03^!t00!z<,C!z<%C!z<370Q7_!z<270!yb,EfDO4S7a!z</~f!#cH0C!sX0FfEO4S7b!z</|fF!z/,|fG!s3,~!s3$!z<&~!z<~!z<,~O2S7c!z<Ic!z<U~!z<&~!z<3H!z<\2!wj%!xy0_!xy3_!xy3_!xy2!su/a!su3a!su3a!su3!#vP-!yn,E!yn%E!yn42Q7b!yn32!y<,GfFO4S7d!yn-71!y<$!yn0!sX-HfGO4S7e!yn-2AfH!ya+2AfI!s3+71!s3$!yn%71!yn~!yn+71O2S7f!ynIf!ynT7!$\o%71!yn3J!yn\5!wj%!xf0b!xf3b!xf0!sb/d!sb3d!sb3d!sb+!yH,G!yH%G!yH45Q7e!yH35!xn,IfHO4S7g!yH/4!xn$!yH0!sX-JfIO4S7h!yH-73fJ!y;,3fK!s3,4!s3$!yH&4!yH~!yH,4O2S7i!yHIi!yHU4!yH&4!yH3L!yH\:!wj%!xS0e!xS-!sO/g!sO3g!sO&!xz,I!xz%I!xz4:Q7h!xz3:!xH,KfJO4S7j!xz/9!xH$!xz0!sX-LfKO4S7k!xz/8fL!xm,8fM!s3,9!s3$!xz&9!xz~!xz,9O2S7l!xzIl!xzU!#fp$Q79!xz3N!xz\>!wj%!x@%!s</j!s<$!xT,K!xT%K!xT4>Q7k!xT3>!wz,MfLO4S7m!xT/=!wz$!xT0!sX-NfMO4S7n!xT/<fN!xG,<fO!s3,=!s3$!xT&=!xT~5GQ7H!xI'7J!wwH=O2Q7K!wo-P!woR4cg02TBS7o!wP,L!wP%L!wP+!$1%%!sX$!$IU'002110!s3&!sF?1!sF31!sF~!sF~!sF~!sFd!x',2!x'%!$4Z$O2S7p!$^W+7p+039p+038Q1N!%U:0!$B2-[O1S7qO1S7r!$;6$sO2S7tf3O2S7u!$Iy'Q6VQ!$Io&Q6XQ6Yf4!#>@$S7vp!$_j&1Q7uQ5wQ54!~^$!$_Q,7u!#3u$1N!sI%O2S7w!$_Q3!sL'7w!$_Q'S7x!sF'b!sF/!$_T-S7y!#3x$!$_W1!su/e!#:,&!$_T:!t&/!$_TE!sU/!$_T:!sJ/!$_T4!sD-!$_T57u!$_T97u!$xuXNQ7tf5O2!$_[N7u!$_[>!vC%WQ7xQ7yp-0!tM'2g02TaS7zQ56g02UAS7{g02UmS7|!sD%VVS7}!sR$[O2S7~Q!s?$Q!s:&!$iL$O!s6+YO2O3S80O3g02W?S81O!$ZY'O3!$>O,WkS8!tQ$!%L@$2O2S83f1!s5&3O2O4S84!$[%C!#=O\!%K#$!'0+%2S85!#=TG85!#=T2!$[i'!tpOg02XIS86!sB7f5O6S8!%LWCQ5Gg02XmS8!yb$!uF&5!uF+9!#@&&sO2S8:O3S8;!u+6!$e$eaO2S8<O3S8=Q!$dH'8;Q85O3S8>!vvH!s[&>Q64O3Q5GQ89!t{+O8!$_9Bi2H4__x!{|%Hi2I4__x!%A;$Ii2J4__p!%Jr$J!{a/Q7pQ1kf4Q1lf1Q3If!vK'?O!#5@+1Nf!uY'@!#7C$f3!sM&Af4O2S8BO!#6+&8BQ1yO!z|%!$`M+!$VU&;!s+$H!s+$I!s+$Jf0Q1lQ3IQ7t!&wb+S8Cf4!%fd-f1p+01PO6!#?2$Q7y!$fc%!uC,!}v$Q7{!}S1ZO2Q80O3S8DQ!}?1S8E!#A]'!}=%!}3$!#Ah%O4S8F!}1}!xI+Q!{g:4O6S8G!|jF!zdF!s+%SQ8:O3!zo&1bO2S8HO3S8!%N@0!$iqN!zo&!}2%I!t,%89O3S8J!zw'!zuD!zm%!zW4!#>q&1O2!#>u%Q!'?r$2K!z8$!u7&Kf!%8&&m!z;$?f3O2S8L!z9B!z3%f!#Pe$!z#-!%gp$`O5!y|%!t^,!yA/!y+[8G!#6UA9!#6UR!#5sC!%+r,4!%hL$3S8M!xXQ!xR%J!#4C'!$lR,!xJ[f2!#3u$!#D5$!s2%2\!#3I+L!$lo5!x5=Q7=f4!x56W!x5'!#@C%!%-:+!$cE'!#EA$J!$XR$]Q7vO5ei2K2Ho!s`$Ki2L2Fq!s2$L!#Fe$!s+$!$m%$A!uF&6[f3!$dH7!$ed&!#Pj+!#OM&Q2>Q!&zI=!%mq$!s$&2S8NO4S8O!$[b;bg02YPS8PO4S8Q!$\sA5Q77O1O1S8RO1S8S!tV:RQ2bO1S8T!sR%U!tW%VO4S8W!$_Q>!'-<-fO2S8XO4S8Y!sY;3VQ!&}I@5LO1S8Z!v-1[O4S8\!sz;4dg02ZmS8]O4S8^!v->4_O1S8_Q!%ox/bO2S8`O4S8a!u+<e!'60+4S8b!sN<jQ4v!sQ,1S8cO4S8d!wiD15Q2!uj&S8eO1S8fQ3vO4S8g!sbA2FO1S8hO1S8i!vx6!s@%jO1S8kO2S8lO4S8m!sy>6kO1S8n!$b^%!s%>!$b`+!s$/S8oO1S8pO4S8!$i#>7qO1S8r!u$08_O2S8sO4S8t!sa;8k!x&02AO2S8uO4S8v!xe?ZO1S8w!t<1SO2S8xO4S8y!weD3_!uU'z!%AH+4S8{!s`A3d!s[%|Q3kO4S8}!sUA!}W%~O1S90Q4vQ2=O1S91O4S92!tqD!|A%S93O1S94Q2=O4S95!z7G7;O1S96O1S97O1S98O1S99Q4vQ3PO1S9:O4S9;!sp>2mO1S9<Q3PO4S9=!wO?`O1S9!#5a08rO2S9?O4S9@!v>B!v9$AO1S9B!#4t;3!#6I%S9CO1O2S9DO4S9E!t$BUO1S9FO1S9G!t$36b!sn%HO4S9I!~$HSO1S9J!tT%KO1S9L!x=$!%-6'S9MO4S9N!ss>5CO1S9O!#4X0yO2S9!w'$!#8C>6sO1S9Rg02\HS9SO4S9T!u,A!vI$1S9U!xc$!wj$VO4S9W!vTB!&xv$9XQ3`O4S9Y!tc?cO1S9ZQ3\O4S9[!|FB~!t#%!'6M7!s2+!#4>03t!#42'9]O!#4I69^O4S9_!ts?lO1S9`!u|$\O1S9aO4S9b!sX>7rO1S9c!xJ,4S9!#8<;4[!t$$WO1S9eO4S9f!ydD!'9e&S9gQ3WO4S9h!wZBe!sU%ig02]bS9jQ8]!te%k!xrB3!s_%l!}S1nO2S9mO4S9!$zd;4a!uM$MO1S9oO4S9p!|3H!'a['S9qQ3!{w$r!s_;2<Q3|O4S9s!t%G1RQ2c!xg/t!#7[-9u!sjJ7;!sj/vQ3qO4S9w!sdG!%|2+S9x!#3W297!#3W$yO4S9z!w\BF!sk%{Q3fO4S9|!sU>2nO1S9}!|B@5Q!|';~O4S:0!t\B!'z,$:1!y:1wO2S:2O4S:3!sfBK!sf%4!#B+-:!#:C;3p!sN06!y4<G!%6W+4S:7!xNK7!uv-:8Q3IQ9jQ:2O!%|>-:9O4S::!syJ8!#AK,S:;Q1cO4S:<!sd%!$MG4!s$w!ts$kQ1lQ2>f!#|=$f4Q9XO2O2S:=!sE,4[!sE-iO!#i],a!s?,:!#jb&:>!$~h,8O!$uQ$!#u\-8OQ!$}a/8N!$}a07C!sI$!$|}-2>!$|x,2>f7!#u1'2>!v{$!so'8!wB&!uM'!w_$?!#PU$9XO2S:@O2S:A!uS0!sK$B!sK&iO2S:CO2S:D!u\,!sH$E!sH%:4O2S:FO2S:G!ug%H!#Q:&0125!tZ,7O3!#vrBg02^?S:I!#\0k!#Z`$2>O2S:JQ5GQ:J!#b>G!sS%!sd%!vF%!%EQ&S:LO7Q!tqt4[O2S:M!tq[!wl$!$v5&S:OO7!tZX8<!tOZ!xs%P!tO+QO7!$$:@!zR,!'l=%!s1$!w1%R!}B/4[!sG0!u_$S!}$-!sD/!tT%T!}/%!#|:&!zE$>!%&S$!s2$Ff!$%'I8Q!%$G18W!s73Y!s73\!s73^!s73a!s73b!s73d!s73g!s73m!s73!%'`28t!s73v!s73y!s73!%'q28}!s729!%'q29!%'q29;!s73=!s73@!s73E!s73I!s73N!s73!w^39T!s73!wo39!wo39[!s73_!s73!w^39!w^39f!s73h!s73k!s73!%0b29p!s73r!s73s!s73!%1+29w!s73z!s73|!s72:!%1=2:3!s73!xJ3:6!s737!s73!%1_2:<!s7%!#=V~!#=V1!tF$8Q!%0Y18W!s73Y!s73\!s73^!s73a!s73b!s73d!s73g!s73m!s73!%3r28t!s73v!s73y!s73!%4'28}!s729!%4'29!%4'29;!s73=!s73@!s73E!s73I!s73N!s73!w^39T!s73!wo39!wo39[!s73_!s73!w^39!w^39f!s73h!s73k!s73!%8t29p!s73r!s73s!s73!%9>29w!s73z!s73|!s72:!%9O2:3!s73!xJ3:6!s737!s73!%9q2:<!s7%!}o~!}o+!tD$!#Ev&6!#Ge$6!#HE%!sB,4[!sB-iO2O2S:U!#Eg+!sB+!#HE$S:VO!$>{-8Q!%;O48QQ!%;@/8P!%;@38QQ!%;10b!%;1-b!%:|,1!&B5$!so':O3Q!#G,8P!s[$!$>yB!#E5m!#C+$8H!#CYG8HQ5GQ!#Fj'!#Fgp!#F\$!tXQ!%iS-!#FN[!tAQ!#FC&!#F@M!'{$$lQ1b!zv6!sD0!#P<0!sA/!#P>&!#F73:!#F7UW!%=Q18Y!s73\!s73^!s73a!s73b!s73d!s73g!s73m!s73!%@Y28t!s73v!s73y!s73!%@j28}!s729!%@j29!%@j29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73!wo39!wo39[!s73_!s73!w^39!w^39f!s73h!s73k!s73!%E[29p!s73r!s73s!s73!%E}29w!s73z!s73|!s72:!%F62:3!s73!xJ3:6!s737!s73!%FX2:<!s7%!#;5~!#;5/!tD$8W!%Ec18Y!s73\!s73^!s73a!s73b!s73d!s73g!s73m!s73!%Hk28t!s73v!s73y!s73!%H|28}!s729!%H|29!%H|29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73!wo39!wo39[!s73_!s73!w^39!w^39f!s73h!s73k!s73!%Mm29p!s73r!s73s!s73!%N729w!s73z!s73|!s72:!%NH2:3!s73!xJ3:6!s737!s73!%Nj2:<!s7%!}\~!}\&!tB$!#Ei&8!#E1$8!#Ei6!sB,!#g,1!s?+!#=m-!u>&8W!%PB48WQ!%P3/8V!%P338WQ!%O|/8S!%O|,8S!%Oo,8S!#Ec,Vf<!#Ec;V!s[$!#Ec~!#Ec7!#ai$8SO2S:!%>5H:W!#En~!#eL$!tXP!#Eng!tAQ!#EnU8S!#E5$8S!#En6!sD/!#En1!sA-!#En;<!#EnUY!%R`18\!s73^!s73a!s73b!s73d!s73g!s73m!s73!%UW28t!s73v!s73y!s73!%Uh28}!s729!%Uh29!%Uh29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73!wo39[!s73_!s73!w^39!w^39f!s73h!s73k!s73!%ZY29p!s73r!s73s!s73!%Z{29w!s73z!s73|!s72:!%[42:3!s73!xJ3:6!s737!s73!%[V2:<!s7%!#;#~!#;#,!tB$8Y!%Zr18\!s73^!s73a!s73b!s73d!s73g!s73m!s73!%]i28t!s73v!s73y!s73!%]z28}!s729!%]z29!%]z29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73!wo39[!s73_!s73!w^39!w^39f!s73h!s73k!s73!%bk29p!s73r!s73s!s73!%c529w!s73z!s73|!s72:!%cF2:3!s73!xJ3:6!s737!s73!%ch2:<!s7%!}I~!}I$!t@$!#EH&:!#Dk$:!#EH6!sB,!#EH1!s?+!#EH6Y!%e@48YQ!%e1/8X!%e138YQ!%dz/2A!%dz,2A!%dm,!$TO%!so'>!#EH;X!s[$!#EH~!#EH=2AO2S:X!#BSHX!#EH~!#EH$!tXP!#EHh!tAP!#EHU2!%K?$Q2A!#EH6!sD/!#EH1!sA-!#EH;>!#EHU\!%go18^!s73a!s73b!s73d!s73g!s73m!s73!%jU28t!s73v!s73y!s73!%jf28}!s729!%jf29!%jf29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73!w^39!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73!%oy29w!s73z!s73|!s72:!%p22:3!s73!xJ3:6!s737!s73!%pT2:<!s7%!#:l~!#:l'!t@$8\!%p%18^!s73a!s73b!s73d!s73g!s73m!s73!%rg28t!s73v!s73y!s73!%rx28}!s729!%rx29!%rx29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73!w^39!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73!%x329w!s73z!s73|!s72:!%xD2:3!s73!xJ3:6!s737!s73!%xf2:<!s7%!}6~!#Dz2<!#DE$<!#Dz6!sB,!#Dz1!s?+!#Dz6\!%z>48\Q!%z//8[!%z/38\Q!%yx/3V!%yx,3V!%yk,3V!#Dz,[f@!#Dz;[!s[$!#Dz~!#Dz=3VO2S:Y!#B,HY!#Dz~!#Dz$!tXP!#Dzh!tAP!#DzU3!'a{%3V!#Dz6!sD/!#Dz1!sA-!#Dz;@!#DzU^!%|~18a!s73b!s73d!s73g!s73m!s73q!s73t!s73v!s73y!s73!&#d28}!s729!&#d29!&#d29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73!w^39!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73!&+w29w!s73z!s73|!s72:!&,02:3!s73!xJ3:6!s737!s73!&,R2:<!s7%!#:Y~!#:Y%!t>$8^!&,818a!s73b!s73d!s73g!s73m!s73q!s73t!s73v!s73y!s73!&/v28}!s729!&/v29!&/v29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73!w^39!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73!&5129w!s73z!s73|!s72:!&5B2:3!s73!xJ3:6!s737!s73!&5d2:<!s7%!|{~!#DT0!$^A$f>!#DT6!sB,!#DT1!s?+!#DT6^!&7<48^Q!&7,/8]!&7,38^Q!&6v/4d!&6v,4d!&6i,4d!#DT,]fB!#DT;]!s[$!#DT~!#DT76M!#ATG6M!#DI~M!tXU!#DIg!tAQ!#DIU4!&_-%4d!#DI6!sD/!#DI1!sA-!#DI;B!#DIUa!&:&18b!s73d!s73g!s73m!s73q!s73t!s73v!s73y!s73!&<W28}!s729!&<W29!&<W29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73!w^39!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:!&A{2:3!s73!xJ3:6!s737!s73!&BE2:<!s7%!#:;~!t<,8a!&B<18b!s73d!s73g!s73m!s73q!s73t!s73v!s73y!s73!&Di28}!s729!&Di29!&Di29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73!w^39!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:!&J52:3!s73!xJ3:6!s737!s73!&JW2:<!s7%!|h}!t:$!#C{&!+SN$f@!#C{6!sB,!#C{1!s?+!#C{6a!&L/48aQ!&Kx/8`!&Kx38aQ!&Ki/8_!&Ki,8_!&K\,8_!#C{,`fD!#C{;`!s[$!$Eo~!$Eo>_O2S:!&TNH:Z!#aQ~!#aQ$!tXP!#aQh!tAP!$EoV_!#CM$8_!$Eo7!sD-!$Eo2!sA,!#D-;D!#D-Ub!&O918d!s73g!s73m!s73q!s73t!s73v!s73y!s73!&QU28}!s729!&QU29!&QU29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73!w^39!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:!&Vy2:3!s73!xJ3:6!s737!s73!&WC2:<!s7%!#:3~!t:'8b!&WK18d!s73g!s73m!s73q!s73t!s73v!s73y!s73!&Yg28}!s729!&Yg29!&Yg29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73!w^39!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:!&_32:3!s73!xJ3:6!s737!s73!&_U2:<!s7%!|U{!t8$!#C`&!%}y$fB!#C`6!sB,!#C`1!s?+!#C`6b!&a,48bQ!&`v/!%OW&!&`|38bQ!&`m/3e!&`m,3e!&``,3e!#Cf+!su+F!#Cl:!sH+E!#~E~!#~EAeO2S:[!#@}H[!#Cr~!#Cr$!tXP!#Crh!tAP!#~EVe!#C9$3e!#~E7!sD-!#~E2!sA,!#Cr;F!#CrUd!&dZ18g!s73m!s73q!s73t!s73v!s73y!s73{!s73}!s729!&fe29!&fe29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:!&l12:3!s73!xJ3:6!s737!s73!&lS2:<!s7%!#:2~!t8%8d!&ll18g!s73m!s73q!s73t!s73v!s73y!s73{!s73}!s729!&nw29!&nw29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73!w^39f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:!&tC2:3!s73!xJ3:6!s737!s73!&te2:<!s7%!|By!t6$!#CL&D!#Bo$D!#CL6!sB,!#CL1!s?+!#CL6d!&v=48dQ!&v-/8c!&v-38dQ!&uw/3j!&uw,3j!&uj,3j!#CF+8cfH!#`-;c!s[$!#C:~!#C:>jO2S:\!#@EH\!#C:~!#C:$!tXP!#C:h!tAP!#C:Vj!#BY%j!#C:7!sD-!#C:2!sA,!#C:;H!#C:Ug!&yi18m!s73q!s73t!s73v!s73y!s73{!s73}!s729!&{c29!&{c29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73!'%Q2:<!s7%!#9e}!t6$8g!'%{18m!s73q!s73t!s73v!s73y!s73{!s73}!s729!''u29!''u29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73!'1c2:<!s7%!|/w!t4$!#Bl&F!#B7$F!#Bl6!sB,!#Bl1!s?+!#Bl6g!'3;48gQ!'3+/3v!'3+38gQ!'2u/8f!'2u,8f!'2h,8f!#Bl+3vfJ!#Bl:3v!s[$!#{t~!#{t>fO2S:!'I:H:]!#Bl~!#Bl$!tXP!#Blh!tAP!#{tVf!#B3$8f!#{t7!sD-!#{t2!sA,!#Bl;J!#BlUm!'6x18q!s73t!s73v!s73y!s73{!s73}!s7292!s73!'8a29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73!'>O2:<!s7%!#9R{!t4$8m!'?218q!s73t!s73v!s73y!s73{!s73}!s7292!s73!'@s29;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73!'Fa2:<!s7%!{tu!t2$!#BF&!+e~$fH!#BF6!sB,!#BF1!s?+!#BF6m!'H948mQ!'H&/8l!'H&38mQ!'Gs/8i!'Gs,8i!'Gf,8i!#BF+8lfL!#^4;l!s[$!#BF~!#BF>iO2S:^!#?QH^!#BF~!#BF$!tXP!#BFh!tAP!#BFVi!#Ae%i!#BF7!sD-!#BF2!sA,!#BF;L!#BFUq!'L/18t!s73v!s73y!s73{!s73}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73!'SM2:<!s7%!#9?y!t2$8q!'TA18t!s73v!s73y!s73{!s73}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73!'[_2:<!s7%!{as!t0$!#Ax&J!#AC$J!#Ax6!sB,!#Ax1!s?+!#Ax6q!']748qQ!']$/8p!']$38qQ!'\q/8n!'\q,8n!'\d,8n!#Ax,pfN!#Ax;p!s[$!#Ax~!#Ax>nO2S:_!#?'H_!#Ax~!#Ax$!tXP!#Axh!tAP!#AxVn!#A?%n!#Ax7!sD-!#Ax2!sA,!#Ax;N!#AxUt!{`%!s7,v!s73y!s73{!s73}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!#9+w!t0$8t!'i?$!s7,v!s73y!s73{!s73}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!{Nq!t-$!#AR&!'m&'!#AR5!sB,!#AR1!s?+!#AR6t!'r548tQ!'q~/8s!'q~38tQ!'qo/8r!'qo,8r!'qb,8r!#AR,sfP!#AR;s!s[$!#AR~!#AR>rO2S:!+:DH:`!#AR~!#AR$!tXP!#ARh!tAP!#ARVr!#@q%r!#AR7!sD-!#AR2!sA,!#AR;P!#ARUv!{`%!s7,y!s73{!s73}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!#8qu!t-$8vQ7m!t?/8y!s73{!s73}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!{;o!t+$!#A+&N!#@O$N!#A+6!sB,!#A+1!s?+!#A+6vQ7n!#A+2v!'@k'fOfNO4S:!$Uo/ufN!#A;2!sX-PfOO4S:!$U~-8kfPO!#AJ'kfQ!#AJ+!,J|$!s~'R!#AJ;u!s[$!#AJ~!#AJ>kO2S:!+MRH:c!#AJ~!#AJ$!tXP!#AJh!tAP!#AJVk!#@i%k!#AJ7!sD-!#AJ2!sA,!#AJ;R!#AJUy!{~%!s7,{!s73}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!#8|s!t+$8yQ:!$M7/8{!s73}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!{$m!t&$!#@|&!0&n$fP!#@|6!sB,!#@|1!s?+!#@|6yQ:b!#@|2y!#@J+QfPO4S:!$T#-8xfP!#@|2!sX-RfQO4S:!$T6/wfRO!#@|'wfS!#@|+wQ!#@|+xfT!#@|;x!s[$!#@|~!#@|>wO2S:!+``H:f!#@|~!#@|$!tXP!#@|h!tAP!#@|V!+yF%8w!#@|7!sD-!#@|2!sA,!#@|;T!#@|U{!{~%!s7,}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!#8iq!t&$8{Q:!$KX/8}!s7292!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!zmk!t$$!#@V&R!#?y$R!#@V6!sB,!#@V1!s?+!#@V6{Q:e!#@V2!,/1,SfRO4S:!$R7-!'{D&fR!#@\2!s^-TfSO4S:!$RL/zfTO!#@\'zfU!#@\+zQ!#@\'!t++V!%Mz;!sH'U!#@h~!#@hAzO2S:!+t$H:i!#@h~!#@h$!tXP!#@hh!tAP!#@hV!,3L%8z!#@h7!sD-!#@h2!sA,!#@h;V!#@hU}!|8%!#3f+2!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!#8ho!t$$8}Q:!$KR02!s735!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!zZi!s~$!#@B&T!#?e$T!#@B6!sB,!#@B1!s?+!#@B6}Q:h!#@B2}!#?b+UfTO4S:!$PY-3kfT!#@<2!sX-VfUO4S:!$Ph/|fVO!#@<'|fW!#@<+|Q!#@<'3kfX!%/&;k!s[$!#@0~!#@0>|O2S:!,/6H:l!#@0~!#@0$!tXP!#@0h!tAP!#@0V|!#?O%|!#@07!sD-!#@02!sA,!#@0;X!#@0T92!{~%!s7,5!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!#8Cm!uE%2Q:!$Is05!s73;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!zGg!s|$!#?b&!&v4$f!&vl6!sB-!#?b1!s?+!#?b592Q:k!#?b19!,S',WfVO4S:!$Ni-9!#Wr$!#?b-!sX/XfWO4S:!$Nx-90fXO3!s3,Y!#?b'9!+tt$!s~'Z!#?b:91!s[$!#?b~!#?b=90O2S:o!#<mHo!#?b~!#?b$!tXP!#?bh!tAP!#?bU9!-Nw$Q90!#?b6!sD/!#?b1!sA-!#?b;Z!#?bU5!{~%!s7,;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!#80k!uC%5Q:!$H<0;!s73=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s73!xJ3:6!s737!s73:!s73<!s7%!z4e!sz$!#?<&X!#>_$X!#?<6!sB,!#?<1!s?+!#?<65Q:n!#?<2!,dw,YfXO4S:p!#?<,2=fX!#?<2!sX-ZfYO4S:q!#?<-4fZO!#?<'4f[!#?<+4Q!#?<'2=f\!#?<:2=!s[$!#?<~!#?<>4O2S:r!#<GHr!#?<~!#?<$!tXP!#?<h!tAP!#?<V!,i$%94!#?<7!sD-!#?<2!sA,!#?<;\!#?<U;!{~%!s7,=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#7ui!uA%;Q:p!uR0=!s73@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!yyc!sx$!#>n&Z!#>9$Z!#>n6!sB,!#>n1!s?+!#>n6;Q:q!#>n2;!#><+[fZO4S:s!#W+-:fZ!#>n2!sX-\f[O4S:t!#>n-9f\O!#>n'9f]!#>n+9Q!#W++:f^!#W+;:!s[$!#>n~!#>n>9O2S:u!#;yHu!#>n~!#>n$!tXP!#>nh!tAP!#>nV!,zt%99!#>n7!sD-!#>n2!sA,!#>n;^!#>nU=!{~%!s7,@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#7bg!u?%=Q:s!uP0@!s73E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!yfa!sv$!#>H&!,a\$f\!#>H6!sB,!#>H1!s?+!#>H6=Q:t!#>H2=!#=n+]f\O4S:v!$/2-Pf\!#>H2!sX-^f]O4S:w!#>H-<f^O!#>H'<f_!#>H+!/I1$!s~'`!$/2;P!s[$!#>H~!#>H><O2S:x!#;SHx!#>H~!#>H$!tXP!#>Hh!tAP!#>HV!'uv$Q9!'vT6!sD0!#>H2!sA,!#>H;`!#>HU@!{~%!s7,E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#7Oe!u=%@Q:v!uN0E!s73I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!yS_!st$!#=z&^!#=E$^!#=z6!sB,!#=z1!s?+!#=z6@Q:w!#=z2@!#=H+_f^O4S:y!#UD-?f^!#=z2!sX-`f_O4S:z!#=z->f`O!#=z'>fa!#=z+!,Qu,9?fb!#UD;?!s[$!#=z~!#=z>>O2S:{!#;,H{!#=z~!#=z$!tXP!#=zh!tAP!#=zV!,O<%9!'oz6!sD0!#=z2!sA,!#=z;b!#=zUE!{~%!s7,I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#7<c!u;%EQ:y!uL0I!s73N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!y@]!sr$!#=T&`!#<w$`!#=T6!sB,!#=T1!s?+!#=T6EQ:z!#=T2E!#<z+af`O4S:|!#=T-Df`!#=T2!sX-bfaO4S:}!#=T-BfbO!#=T'Bfc!#=T+BQ!#=T+Dfd!#=T;D!s[$!#=T~!#=T>BO2S:~!#:_H~!#=T~!#=T$!tXP!#=Th!tAP!#=TV!-Kk%9!'Lq6!sD0!#=T2!sA,!#=T;d!#=TUI!{~%!s7,N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#7%a!u9%IQ:|!uJ0N!s73Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!y,[!sp$!#=-&!,TD$f!,T|6!sB-!#=-1!s?+!#=-6IQ:}!#=-2I!#<T+cfbO4S;0!#=--Hfb!#=-2!sX-dfcO4S;1!#=--GfdO!#=-'Gfe!#=-+GQ!#=-+Hff!#=-;H!s[$!#=-~!#=->GO2S;2!#:9G;2!#=-~MQ5GQ!tXQ!#=-g!tAQ!#=-V!//v$Q9G!#=-7!sD-!#=-2!sA,!#=-;f!#=-UN!{~%!s7,Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#6n_!u7%NQ;0!uH0Q!s73T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!xrY!sn$!#<`&!+IM$f!+J,6!sB-!#<`1!s?+!#<`6NQ;1!#<`2N!#<-+efdO4S;3!#<`-Mfd!#<`2!sX-ffeO4S;4!#<`-LffO!#<`'Lfg!#<`+LQ!#<`+Mfh!#<`;M!s[$!#<`~!#<`>LO2S;!-z$H;5!#<`~!#<`$!tXP!#<`h!tAP!#<`V!&F{$Q9!&GY6!sD0!#<`2!sA,!#<`;h!#<`UQ!{~%!s7,T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#6[]!u5%QQ;3!uF0T!s73W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!x_W!sl$!#<:&!'Dc$f!'EC6!sB-!#<:1!s?+!#<:6QQ;4!#<:2Q!#;`+gffO4S;6!#<:-Pff!#<:2!sX-hfgO4S;7!#<:-OfhO!#<:'Ofi!#<:+OQ!#<:+Pfj!#<:;P!s[$!#<:~!#<:>OO2S;8!#9EH8!#<:~!#<:$!tXP!#<:h!tAP!#<:V!0sq%9O!#<:7!sD-!#<:2!sA,!#<:;j!#<:UT!{~%!s7,W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#6H[!u3%TQ;6!uD0W!s73Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!xLU!sj$!#;l&!0JF$fh!#;l6!sB,!#;l1!s?+!#;l6TQ;7!#;l2T!#;:+ifhO4S;9!#;l-Sfh!#;l2!sX-jfiO4S;:!#;l-RfjO!#;l'Rfk!#;l+RQ!#;l+Sfl!#;l;S!s[$!#;l~!#;l>RO2S;;!#8wH;!#;l~!#;l$!tXP!#;lh!tAP!#;lV!%{I$Q9!%|#6!sD0!#;l2!sA,!#;l;l!#;lUW!{~%!s7,Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#65Y!u1%WQ;9!uB0Y!s73[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!x9S!sh$!#;F&!+1_$f!+2?6!sB-!#;F1!s?+!#;F6WQ;:!#;F2W!#:l+kfjO4S;<!#;F-Vfj!#;F2!sX-lfkO4S;=!#;F-UflO!#;F'Ufm!#;F+UQ!#;F+Vfn!#;F;V!s[$!#;F~!#;F>UO2S;!/\RH;>!#;F~!#;F$!tXP!#;Fh!tAP!#;FV!1?E%9U!#;F7!sD-!#;F2!sA,!#;F;n!#;FUY!{~%!s7,[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#5zW!u/%YQ;<!u@0[!s73_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!w~Q!sf$!#:x&l!#:C$l!#:x6!sB,!#:x1!s?+!#:x6YQ;=!#:x2Y!#:F+mflO4S;?!$zV-`fl!#:x2!sX-nfmO4S;@!#:x-XfnO!#:x'Xfo!#:x+XQ!#:x'3`fp!$zV;`!s[$!#:xp:L!#9>AK!#:C~M!t'0S;A!t[H!$LRh!tD,B!tDH!#:IO:RQ1lQ9!%YL6!s9$S;C!sG'!#:D2!sD$D!sD&!#:G;p!#:GU[!{M%!s7,_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#56U!u,%[Q;!/0i0_!s73b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!wkO!sd$!#9y&!'^L$f!'_+6!sB-!#9y1!s?+!#9y6[Q;@!#9y2[!#9G+ofnO4S;E!#9y-\fn!#9y2!sX-pfoO4S;F!#9y-ZfpO!#9y'Zfq!#9y+Z!#9y,\fr!#9y;\!s[$!#Ms~!#Ms>ZO2S;G!#J~HG!#Ms~!#Ms$!tXP!#Msh!tAP!#MsV!%TX$Q9!%U66!sD0!#:U2!sA,!#:R;r!#:RU_!{~%!s7,b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#5TS!u'%_Q;E!u<0b!s73d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!wXM!sb$!#:+&!1-?$fp!#:+6!sB,!#:+1!s?+!#:+6_Q;F!#:+2_!#9R+qfpO4S;H!#`y-^fp!#:+2!sX-rfqO4S;I!#:+-!#9^$!s3+s!#:++\Q!#`y+^ft!#`y;^!s[$!#:+~!#:+>\O2S;!/WqH;J!#:+~!#:+$!tXP!#:+h!tAP!#:+V!03O%9!%Pr6!sD0!#:+2!sA,!#:+;t!#:+Ub!{~%!s7,d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#5AQ!u%%bQ;H!u:0d!s73f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!wEK!s`$!#9^&!'i^$f!'j>6!sB-!#9^1!s?+!#9^6bQ;I!#9^2b!#9++sfrO4S;K!#9^-afr!#9^2!sX-tfsO4S;L!#9^-`ftO!#9^'`fu!#9^+`Q!#9^+afv!#9^;a!s[$!#9^~!#9^>`O2S;!-&PH;M!#9^~!#9^$!tXP!#9^h!tAP!#9^V!%5J$Q9!%6$6!sD0!#9^2!sA,!#9^;v!#9^Ud!{~%!s7,f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#5-O!u#%dQ;K!u80f!s73h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!w2I!s^$!#98&!1JY$ft!#986!sB,!#981!s?+!#986dQ;L!#982d!#8^+uftO4S;N!#98,!07w&ft!#9>2!s^-vfuO4S;O!#9>-cfvO!#9>'cfw!#9>+cQ!#9>'!t++x!&Dg;!sH'w!#9J~!#9JAcO2S;P!#6UHP!#9J~!#9J$!tXP!#9Jh!tAP!#9JVc!#8i%c!#9J7!sD-!#9J2!sA,!#9J;x!#9JUf!|8%!s7,h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#5,M!t}%fQ;N!u60h!s73k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!vwG!s\$!#8|&v!#8G$v!#8|6!sB,!#8|1!s?+!#8|6fQ;O!#8|2f!#8D+wfvO4S;Q!#K6-efv!#8v2!sX-xfwO4S;R!#8v,4[fxO3!s3,y!#8v'4[Q!#K6+efz!#K6;e!s[$!#8j~!#8j7:!#H6';A!$'ow!#I>H:!#JY0S;S!#88_!tDQ!#88&S;T!#8;M4[O2Q;C!#831!s<$!#8>%iO2S;U!#86-!sD-:4O2S;V!zl'!#89/z!#89Uh!{M%!s7,k!s73n!s73p!s73r!s73s!s73u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#4/K!t{%hQ;Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vd3Q!vdH!sZ$!#7k&x!#76$x!#7k6!sB,!#7k1!s?+!#7k6hQ;R!#7k2h!#79+yfxO4S;W!$%a-Wfx!#7k2!sX-zfyO4S;X!#Ic-gfzO!#Ic'gf{!#Ic+g!#7k+3Wf|!$%a;W!s[$!#IW~!#IW>gO2S;!-|pH;!/#e~!/#e$!tXQ!#IWh!tAP!#IWVg!#7f$9g!#IW7!sD-!#IW2!sA,!#IW;|!#8DUk!{~%1!#4M-R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4M2R!#4ML!vQ+W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQ3W!vQF!sX$!#7v&!'aG$f!'b#6!sB-!#7v1!s?+!#7v6kQ;X!#7v2k!#7D+{fzO4S;Z!#Hc-!0ir$fz!#7{2!s]-|f{O4S;[!#7{-if|O!#7{'if}!#7{+!,=y,!t''~!#Hm;!sG&}!$MctO!#6KAN!#7P`;S!t-H!$M6h!#I6+\!tDH!$M6PSQ1lQ9!,<w1;U!s<'!#6q2iO2S;]!sD&!#6t;~!#6tUn!z|%1!#38-X!#382X!#382X!#382X!#382X!#382X!#382X!#382X!#382X!#382X!#382X!#382X!#382X!#382X!#38J!v>+Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>3Z!v>D!sV$!#6N&!'We$f!'XE6!sB-!#6N1!s?+!#6N6nQ;[!#6N2!2KK,}f|O4S;!-Hi-9mf|!#6I2!sX-~f}O4S;!-Hr-9lf~O!#6I'lp+01@!#6L+l!#6L,mp+01A!#6J;m!sa'!#GO~!#GO>lO2S;!+m2H;!+p#~!+p#$!tXQ!#GOh!tAP!#GOV!$dj$Q9!$eH6!sD0!#7\2!sA,!#7Y:!ys$!#7\Up!|2%1!#43-[!#432[!#432[!#432[!#432[!#432[!#432[!#432[!#432[!#432[!#432[!#432[!#432[!#43H!v'+^!v'3^!v'3^!v'3^!v'3^!v'3^!v'3^!v'3^!v'3^!v'3^!v'3^!v'3^!v'3^!v'3^!v'B!sT$!#76&!2-p$f~!#766!sB,!#761!s?+!#766pQ;_!#762!1#O+p+01@f~O4S;!+ee-9of~!#792!s[1A!#68$4S;!+ek-4a!#6n&!s6/B!#hR+aQ!#7B+op+01C!#7B;o!sa'!#7B~!#7B78<!#4B&;B!#6ev!t--\!#6;_!so,!#G9F!#h'+c!#6>M4aO2Q;D!#661!s<%]!#6--4!3x}%4a!#gx%d!zI'!#612C!#61Ur!{,%1!~s/!-642!s72w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!~sD!up+!+Zy2!s72u!s73w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!up=!sR$!z9&!#3Q$2Q1l!s0$!#5i5!sH4!#5o0!sE3!#5u6rQ;b!#5u2r!#5@/!5gE%4S;e!#fS-M!#5@&!#5{/!sa1!5h,$O4S;f!#F<-q!#5O&!s6/D!#F?+q!#5{+!t5%E!#fe;M!sa'!#F?~!#F?>qO2S;g!#CJHg!#F?~!#F?$!tXP!#F?h!tAP!#F?V!61S%9q!#F?7!sD-!#F?2!sA,!#F?>E!#74Us!|D%!#41/!+VA2!s72z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!#41A!u]+!+?G2!s72w!s73z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!u];!sP$!#6f,C!#5}'C!#6f9!sH0!#6f4!sE/!#6f6sQ;f!#6f2s!#6'/D!sm%4S;h!#6f-|!#6'&!#6f/!sa1E!#5\$4S;i!#6f,2<!#6:&!s6/F!#6f'2!'/X-!t5$G!#6f;|!sa'!#6f~!#6f76:!#3fG6:!#6[~M!tXU!#6[g!tAQ!#6[U2!'-r%2!'/S7!sD/!#6[1!sA-!#6[>G!#6[Uu!|9%!#3k/f!#3k2f!#3k2f!#3k2f!#3k2f!#3k2f!#3k2f!#3k2f!#3k2f!#3k2f!#3kB!uJ+!+5_2!s72z!s73|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!uJ9!sN$!#65,E!#5L'E!#659!sH0!#654!sE/!#656uQ;i!#652u!#5R/F!sm%4S;!+Fd-!4%1,1E!#6;2!sg1G!#51$4S;!+Fs-9t!#5g&!s6/H!#E{+tQ!#6;'!t;/I!#6A:!sK/H!#F/~!#F/AtO2S;!+D>H;!+G3~!+G3$!tXQ!#F/h!tAP!#F/V!2|Q%9!$Xw6!sD0!#F/2!sA,!#6R>I!#6RUw!|V%!#3u/i!#3u2i!#3u2i!#3u2i!#3u2i!#3u2i!#3u2i!#3u2i!#3u2i!#3u@!u7+!+=F2!s72|!s72:0!s733!s735!s736!s737!s73:!s73<!s7%!u77!sL$!#6+,G!#5C'G!#6+9!sH0!#6+4!sE/!#6+6wQ;k!#6+2w!#5C/!6:u$O4S;!+=--3q!#5C&!#5~/!sa1I!#4h$4S;!+=7/v!#5L&!s6/J!#5~+vQ!#E;+!t5$K!#E;;q!sa'!#5r~!#5r>vO2S;!+:NH;!+=C~!+=C$!tXQ!#5rh!tAP!#5rV!$U7$Q9!$Um6!sD0!#5r2!sA,!#5r>K!#5rUz!|D%!#3P/!+8f2!s723!s735!s736!s737!s73:!s73<!s7%!#3P;!t|+!+3V2;!+3V2!s723!s735!s736!s737!s73:!s73<!s7%!t|5!sJ$!#5L,I!#4c'I!#5L9!sH0!#5L4!sE/!#5L6zQ;n!#5L2z!#4i/J!sm%4S;!+3>-9y!#4i&!#5L/!sa1!6I;%4S;!+3G/x!#4x&!s6/L!#5L+xQ!#5L'!t5%M!#rF;y!sa'!#5L~!#5L>xO2S;!+0^H;!+3S~!+3S$!tXQ!#5Lh!tAP!#5LV!$Rp$Q9!$SN6!sD0!#5L2!sA,!#5L>M!#5LU|!|D%!#3=/!+-v2!s725!s736!s737!s73:!s73<!s7%!#3=9!ti+!+%f2!s723!s735!s736!s737!s73:!s73<!s7%!ti3!sH$!#4~,K!#4='K!#4~9!sH0!#4~4!sE/!#4~6|Q;q!#4~2|!#4C/L!sm%4S;!+%N-3f!#4C&!#4~/!sa1M!#3t$4S;!+%W/{!#4R&!s6/N!#4~+!4Of$!t5-O!#CL;f!sa'!#4~~!#4~>{O2S;!'~nH;!+%c~!+%c$!tXQ!#4~h!tAP!#4~V{!#4E%{!#4~7!sD-!#4~2!sA,!#4~>O!#4~T:0!|D%!#3&/!'}-2!s726!s737!s73:!s73<!s7%!#3&7!tV+!'wv2!s725!s736!s737!s73:!s73<!s7%!tV1!wj/!~-%!#3o&M!#4X9!sH0!#4X4!sE/!#4X5:0Q;!%0U0AQ:0!#3u/N!sm%4S;!'w^-9~!#3u&!#4X-!sa2!6d/%4S;!'wg/}!#4+&!s6/P!#4X+!2gS$!t5-Q!#BX;~!sa'!#4X~!#4X>}O2S;!'t~H;!'ws~!'ws$!tXQ!#4Xh!tAP!#4XV}!#3w%}!#4X7!sD-!#4X2!sA,!#4X>Q!#4XU3!|D%!~o0!'s>2!s727!s73:!s73<!s7%!~o6!tC+!'n-2!s726!s737!s73:!s73<!s7%!tC/!#422O!#3I'O!#429!sH0!#424!sE/!#4263Q;w!#4223!#3O/!6p]$O4S;!'mn-:2!#3O&!#42/!sa1Q!#3$$4S;!'mw-:1!#3^&!s6/R!#42':!5k{$!t5-S!#42:!sE%R!#42~!#42@:1O2S;!'k6H;!'n'~!'n'$!tXQ!#42h!tAP!#42U:!2u0%:1!#426!sD/!#421!sA-!#42>S!#42U5!|D%!~\0!'iN2!s72:!s73<!s7%!~\4!t0+!'d>2!s727!s73:!s73<!s7%!t0,!#3d2Q!~{+Q!#3d9!sH0!#3d4!sE/!#3d65Q;z!#3d25!#3%/R!sm%4S;!'c~-!0$L&!#3/&!#3j/!sg1S!~`%4S;!'d5-:4!#3>&!s6/T!#3j+!+hw,!t;/U!#yv;!sK-T!$obtQ!~<B!%Jea;T!t-H!~oE;c!soH!$o5PT!}\$!+gP1;V!s<'!z5+;d!s9&!~,?U!~,V6!ze%!|j0!'^#2!s72<!s7%!|j2!su+!'Xo2!s72:!s73<!s7%!su'!}_3S!|v+S!}_:!sH0!}_5!sE/!}_76Q;}!}_36!|v0!7,u%4S;~!}_:S!}_3!sg1!7-c$O4S<0!}_-3p!},'!s6/V!}_+3p!}_9W!}_GV!#>W~!#>W@3pO2S<1!#;bG<1!#>W~MQ5GQ!tXQ!#>Wg!tAQ!#>WU3!42Z%3!&'B6!sD0!#>W1!sA-!#3P>W!#3PU7!|V%!~H0!'TI2;}!~H3!sb+~!sb3~!sb3~!sb+!#3&2U!~A+U!#3&9!sH0!#3&4!sE/!#3&67Q<0!#3&27!~A0V!sm%4S<2!#3&,!50g,!~G$!#3&/!sg1W!}l%4S<3!$Gp-G!~P'!s6/X!#3&'2GQ!#3&'!t;/Y!%a|;!sK-X!#3&~!#3&@2GO2S<4!|5I4!#3&~!#3&$!tXP!#3&h!tAP!$H/V!'dI%2!'e&7!sD/!#3&1!sA-!#3&>Y!#3&U:!|V%!~5/<0!~51!sO+2!sO32!sO&!~\3W!}s+W!~\:!sH0!~\5!sE/!~\7:Q<3!~\3:!}s0!7Dq%4S<5!#V#-9!}s'!~V0!sa1!7EY$O4S<6!#I;-8!}|'!s6/Z!#I;+!3XG$!t5-[!#V#;9!sa'!#V#~!#V#>8O2S<7!{UI7!~J~!~J&!tXP!~Ji!tAP!#V#V!27>$Q:!27t6!sD0!#V#2!sA,!~J?[!~JV<!|D%4!3p$/:<Q<5!s<$!}|3Y!};+Y!}|:!sH0!}|5!sE/!}|7<Q<6!}|3<!}A0Z!sm%4!#I[-c!}>'!}y0!s^1!tl$ZO!'eX-:;!}J'!s6/\!}v,;Q!#IR+!t2$]!#IL;c!sa'!}v~!}v@;O2S<!'M[H<!'PP~!'PP$!tXQ!}vi!tAP!}vW!4Y+$Q:;!}v8!sD-!}v3!sA,!}v?]!}vL4cQ7o!}R3Z!|i+Z!}R:!sH0!}R5!sE/!tv/!3vx71!3rx:1!sFB!3s@%!sF~!sFA11!tn~!tnf!sF~!sF~!sF~!sF2!x-~!x-~!x-~!x-~!x-w!sF~!sFh!yv~!yv~!yv~!yv~!yv'!#:i-!5?N+!#:c4!sB-!#:]0!s?,!#:W+Q1oQ:=Q:>!3f&+9Q!5N8$5O2Q1]f4O5f0!tG,!547'!tG&!4-1'9p+03;p+03:!sg&6O2S<9Q1]f5p!5Re&3Q<9!4,:8<!,=Z%1N!sI%O2S<:!4,:%S<;!u<'\!sO+<:!4,=%S<<O2S<!6Xs%Q4b!sI/!4,@/<>!uh%!4,@1!sx/!4,@C!t&/!4,@E!sU/!4,@:!sJ/!4,@4!sD-!4,@5<9!4,@9<9!4,@Z1Pf8O2S<?!4,CN<9!4,CC54Q<=Q<>!s/$;Q<!5TV&!#J'2!3y`x!%G}%!3y`&S<@!#GVA9!#Iv/S<A!4%[b!3yQ$!4%a&89O3S<B!#H]G!s[%<B!5gU$<C!so0!#LI$1VO2O3!#H~+!3t;G!wG&:A!z+%f1Q1Nf1f!|9$!0dU$!}E$D!3_D$<E!5{<%!&0u%!#OH&!3t6+f0f7Q1P!8KM$212<Q<;!5ge'p-0!4&J0!4$01~Q8DO3!4#}2<F!y-,!41sZ<@Q87!40gZ!y<B8!s+-5Q8:O3S<!#gA'~O2O3!ws$!4#7'!4$o96O6S<H!3{+a!4$K$!43~+!4$KM!zG+O8O8S<I!3zkMI!s+$Ji2M4__p!~y%M!x[31kQ:?f!71t&lQ3IQ8A!v?$f1O2!#9L%Q8K!3Sd%!5lC%3f4O2S<J!3{@0S<K!z95!4/k-!s+$Mf0!so$PQ7tO2S<LQ1lf7Q9XO!8AB+!zl&p!$-A%2bO!ua%<!u53!zDg87Q!#3J0!{&QH!#3dF<!'-\&S<M!ycc5!yc$!4%VP!#4I$!4%K/S<N!ycU!y[;f3Q:@!y[$f5!#4_$8AO2S<!$@o$f4!4%o-<J!4%o8S<P!yUJ8CQ!#A'$7!yJ>Y!yJ'!#=:%!4&7$3O!#WZ$Kf!#b%&!#B|&!#Aw+!#B|1!s?+!#B|&Q1oQ:UQ:V!#Bz+;!#=6%!t_$]f6!#Bz,4[!5FA+!t%&!#Bz';p+03=p+03<Q<?Q1]f7p!5m_&5Q<?!#Bp9?!vj,?!#Bp%Q!#Bp'R!tF'\!sO+<Q!#Bp'SO2S<T!sI'b!sI/!#Bp0UO2S<V!#Bs6!s{-!#BsD!t,-!#BsF!sU-!#Bs;!sJ-!#Bs5!sD,!#Bs6?!#Bs:?!#Bs]:!4I5P<?!#BpBS<WQ54Q<TQ<UQ4WQ<RQ<!2z7$!#Bs~!#Bs/M!#Bs1X!#BsG!&&7'<Y!4EPj:M!#=@$!#BpI!#Bb74]!#Bb]!3eR&!6$Z$[O2Q!#Ba&!#BV&!t,$!#BV:9!#BV1S!#BV;!#B0gX!#B00!#>oV!#>g<Bf3O2Q!#=|K!#=q$!,g<$!#7M+9!#7M'Tp+02d!#=q~87Q!zH0!#;9rCO2Q!#:TQ4[!5NT$!v,:[!#:T/QQ6?O2S<Zef5!#:W0!#:;&!#9Q'!#:;$!#9QS<VQ<WQ4W!#3s$!uY0!4D<-!4TMw!%nf%!#3k+[!#3kG!%ni'<\!#C<[87Q!#Bg0!u5W=!#4FS!#Iy'!4E-Q!zI'!we/:G!4R1$!#BB$!x~$8@Q1Nf2f3O2S<]O!#>c']!4Qc$4O!4QcL8C!za8O!4QP&<Ue!#4t}[!#4t~E!#4tX:4!#4t~!#4tB\!#4t}F!#4tUa!#4tI!#4i3!4n\=F!#e:/!sF2212K!s+$!4Ki-B!s+$5O4i2N3Fsl!s5$Ni2O3Fsv!s3$O!6:q&!#x$%0!6:q,!7B1+o!6t$44kQ1]Q4m!68}34mQ1]g02^cS<^!sD$g02`6S<_!sI+!4J;+oO4Q1kQ!sB/!7BA,!sB3!#G]'2<!sB$g02aJS<`!sG,!7@h3!si$4QQ!sK+1!7@Z54!xJ%Q1kQ3?!sQ0!7@`3!sQ-!tg,g02b]S<aQ1QQ5EO1S<b!u23g02d;S<cQ3j!sA&`!sA-eZS<dQ1QQ3ZO1S<e!sI%!vs/z!6RU+!w9$I!uj,!7Da,4!#GV8Q!7G0'30O2f;!t$,2!x6;3!x6%Q!x1&!u@,3!x+>3!x+>3!x+4!uy,3!x#G4!x#M4!x#J3Q<aQ!wr43Q!wm73Q<dQ!w`43!w`=3!w`H!ss/4!w:;4!w:>4!w:>4!w:>4!w:G5!w:M5!w:J4!w:84!w:84!w:84!w:=4!w:E!{r-4!$9R$!6@R+!wE:7!wE>7!wE>7!wE>7!wEG8!wEM8!wEJ7!wE87!wE87!wE87!wE=7!wEF!tE/8!vw>8!vw>8!vw>8!vwG9!vwM9!vwJ8!vw88!vw88!vw88!vw=8!vwC!{<-8!{<$!tP+:!w&>;!w&>;!w&>;!w&G<!w&M<!w&J;!w&8;!w&8;!w&8;!w&=;!w&D!tC/<!vY><!vY><!vYG=!vYM=!vYJ<!vY8<!vY8<!vY8<!vY=<!vYA!z[-<!z[1>!vd>?!vd>?!vdG@!vdM@!vdJ?!vd8?!vd8?!vd8?!vd=?!vdB!tA/@!v;>@!v;GA!v;MA!v;J@!v;8@!v;8@!v;8@!v;=@!v;?!yw-@!yw1B!vF>C!vFGD!vFMD!vFJC!vF8C!vF8C!vF8C!vF=C!vF@!t%/D!uuGE!uuME!uuJD!uu8D!uu8D!uu8D!uu=D!uu=!y;-D!y;%!t4'F!v$GH!v$MH!v$JG!v$8G!v$8G!v$8G!v$=G!v$>!uQ2I!uQMI!uQJH!uQ8H!uQ8H!uQ8H!uQ=H!uQ;!xQ-H!xQ$!u\/K!u\ML!u\JK!u\8K!u\8K!u\8K!u\=K!u\<!t|2M!t|JL!t|8L!t|8L!t|8L!t|=L!t|9!wX-L!wX$!u//O!u/JO!u/8O!u/8O!u/8O!u/=O!u/:!t9/P!tO8P!tO8P!tO8P!tO=P!tO7!vV-P!#:p0R!tZ8S!tZ8S!tZ8S!tZ=S!tZ8!t7/T!t78T!t78T!t7=T!t75!ui-T!ui1V!tB8W!tB8W!tB=W!tB6!sw/X!sw8X!sw=X!sw3!u9-X!#9Y0Z!t&8[!t&=[!t&4!s_/\!s_=\!s_1!ta-\!#X=0^!sj=_!sj2!#m2'4tQ4uO2S<f!s4$!6t{$!$je%f2f1O4Q4sO3!7tU%1O2S<gQ1Hp+03bQ4vf3!7N%$4xf3f2O2O1O3f0!sn&7?!sb/4!7}5$_Q4vf6!s\+6f5O2O1S<h!74F6!sP$!#r4'!s_&<hO2S<i!74N4!sT-<i!74R6!sG1!74VD!sw2!74Z$<j!$1u>!t23!7{Q,<k!$1|;!s\3!7{U$<l!$2'5!sQ3!7{Y$<m!$22/!sK2!7{]%<n!$1x/!wN'k!$ow'<h!7NW$<oO2S<p!sT8mO3Q!sF%q!$2UM4vf8!7NY4!xq%8f7O2O1Q!7zT+pB!$2h-S<rO2S<s!tZ5z!u00!7Ne&O2S<tO2S<!{>$vO2S<wO2S<xO2S<yO2S<zO2S<{O2S<|O2S<}O2S<~O!761&<~Q4WQ<jQ<}!s8'|!s8$kQ<{!s8'z!s8$lQ<y!s/$mQ<x!s/$nQ<w!s/$pQ<v!s/$qQ<uQ54Q<sQ<tg02g7S=0!u&$rf6Q=0!vU-!}417f0!}4'!vl57!vl%7!vl47f6!vl%!s4&0!}K%!vw/f5Q5!t<'7D!t0+!}]%5O2S=1!w25!yh%3S=2!w9,<hO3S=3O2S=4O2f1Q5kQ=1Q=4f0!s1$2Q=3Q5U!sm,O2!s5&<hO2!7Hn,3!s$;i2P2H!#u;$!8$F$G!71#1!#u4,!#vP$!uY%!yP%!vy&<f!#4`%aQ4vf!v;,2f1!v;%!#@0$pB1!s`$1127Q!7`V-`!#pa:`!#h-,S=!#h10`!#`40S=6!sE3!#Xv-S=7!sE2!#RD/S=8Q!#:w-`!#LN6S=9Q!#I~1a!#GH<S=:Q!#EM1a!#CD<S=;!tn2!#@B%S=<!s?3!#=p$S==!u%2!#;v%S=>!vc3!#:T0S=?!#:W+`!#:W0S=@O2S=AO2S=BO2S=CO2S=DO2S=EO2S=FO2S=GO2S=HO2S=IO2S=J!$2C-_!u_$!xD1p+03\p+03YQ4k!7GH9k!#9|+k!$Do$=K!#9x4!sL&=K!#9t6!sC,!#9pD!so-!#9l$=L!#9l?!t&-!#9h,=M!#9h<!sX-!#9d$=N!#9d6!sM-!#9`$=O!#9`0kO2S=P!sJ&!#9_%=Q!#910kQ4kO3S=RQ5|O2S=S!sE4!$DxU4kQ!7G]Nk!$Dq0S=TO2S=UO2S=VO2S=WO2S=XO2S=YO2S=ZO2S=[O2S=\!#8g'=\Q4WQ=LQ=[!s8'Z!s8$MQ=Y!s8'X!s8$NQ=W!s/$OQ=V!s/$QQ=UQ54Q=SQ=TQ5kQ!v+$!#5t&k!#5p'1yO2S=]!#5k:!%,FC!$XpE!$_M%!5-R-!52d:A!52^0!5-u,=^O2S=!1DR+!%&/:!y<$=^!%%7+Q=Pe!u<bQQ12Q=_!5Vy4!tU@NQ=^!$SN+!t]+!sA+5w!sA&e!{4&!$R^$^!7]'$=5Q=J!#3N9!#8S%!#3N-m!#3N9m!#3N+m!#3N%`!#3N4!sL&=`!#3N6!sC,!#3ND!so-!#3N%a!#3N?!t&-!#3N-b!#3N<!sX-!#3N%c!#3N6!sM-!#3N%d!#3N0mO2S=!w@%`!#3N'f!#3/0m!$QB+S=g!sB4mO3S=h!sE&i!#3QNm!#3QOm!#3Q-S=jO2S=kO2S=lO2S=!u?$nO2S=oO2S=pO2S=qO2S=rO2S=s!#3T+s!~v$aQ=r!s8'q!s8$bQ=p!s8'o!s8$cQ=n!s/$dQ=m!s/$fQ=l!s/$gQ=kQ54Q=iQ=j!zf$h!#3],mO2Q!#3R<!#3T{!5H>'!s5/!5H_,96!#3]:!#3c&tO2S=u!#3cIt!#3c-e!#3chu!#3cTt!#3c<t!#3c2`!#3c%Z!#3c%6Q=Ig02gQS=!#3h6!#Dy,p+03\f!$;x/!#ID+!#JZ&!#ER2wQ4sO3S=x!8U%%2!zY$yg02i0S=z!vg&!8eF33gO3O1S={O1S=!|d$}!}'$!{m$=|Q!8eI>3cQ1dQ={O1O2S=~!#5M'=~Q!sq$>0!84V9!sR'>0!84V,S>!%E\,=wQ=wO3S>2!s:,!up,!#G}/>3!sQ$!sN6!#H-0>4!sN<!#H75>5!sT<!#H=4S>6!sT<!#H=4S>7!sT;!#H@&>8!sH<!#HI%>9!sH<!#HR%>:!sH%4!&G_3S>;O2S><Q!xZ/!y05h!y0$>=O1S>>!xwAdQ1dQ>=!xw$>!$e_+>?Q>>O2S>@!xw:!sR'>@!xw0AQ=z!#J\+c!x7,!8:O0>B!sv$!sN-!83oGiO3S>!8kA53c!7qU=>!8kAL3c!83o8!tF$D!7Yb3c!7qT+!sD9!7qT&!sD'!sA-!7qT&!sA%!xP/EQ><Q!v?2d!v?JjO3S>F!v?6d!v??F!v?Md!v?9!tF$G!uy4d!v?-!sD8!v?+G!v?1d!v?-G!v?3HQ=z!7`K5f!7s,5>I!sF,e!7r34>J!w2$!sK-f!sK6KQ=z!8dc%g!#3x53S>LQ!#U1$!sK%h!#3o5!8eU3h!#3f5!8eU'S>M!tg$!s~1i!s~Gi!s~ANQ!#9G0p+0!9rW%>OO2S>P!#3]+>O!#3@@j!8HL$!sh+O2S>Q!#3G+QQ!sx%R!#3G:!sR&>R!#3G/S!uo$P!#541p+0!7VG$S>T!tdAk!td,!9Ps%S>!7h4+>UQ>TO2S>V!td;!sR&>V!td0W!z1$}Q31Q><!s/&=zQ36Q37Q><!s/&=zQ3<Q3=!s8$!s/$=zQ8CQ<LQ><!s/&!#5u,4!8B>I49O3S>X!8>j%>Y!|S/4!8BA>>X!~7L4!8BA8!tI%Z!}q34!8BA,!sD9!~7+Z!~704!8BA,!sA%!w&,[!xh$!uT14!8|A>!v@-:O3S>\!udM4!ud9!sm$]!uF44!ud-!sD8!ud+]!ud14!ud-]!ud1^Q=z!~9+46!~9=S>_!~<+46!~<=S>`!v_$!sT-7!sT?a!zI07!w/J=O3!w+@S>b!v;07!w/9=O3S>c!vi47!w/-!sD8!w/+c!w/17!w/-c!w/,S>d!v2$!tb18!tb9>O3S>e!tD48!tb-!sD8!tb+e!tb18!tb-e!tb/f!w@09!t\9?O3S>gO1O5S>h!tA09!t_-g!t_49!t_-g!t_19!t_-g!t_'S>i!vA$!t21:!9+~,!tc-@O3S>!8Mi34:!tB-!8Mi04:!tB-!8Mi'S>k!uy0;!t<9AO3S>l!uy%!8LB/4;!t?-l!t?1;!t?-!sA$O2S>n!uY$!sj1<!9/;,!tC-BO3S>o!sz1<!sz-o!sz'p!u90=!st9CO3S>q!u9%r!sT0!sw+!sD&s!tq$!sJ->!sJ,!sx/DO3S>t!sZ%ug02iMS>v!#J#:4E!#J#$wO1S>xQ1mO3S>y!#<&:4AQ1dQ>w!#;{$z!#;{+zQ>xO2S>{!#;{:!sR&>{!#;{'S>|!uG$yQ!tl1!tc%1O1S>}!t^&~!t^A!sZ-O2S?0!te+?0Q>}O2S?1!te:!sR'?1!te,?2!te$~Q54Q>2Q>;Q5U!#Ql$O2O3S?3i2Q2H!#t\$QQ?2!u5$!tj7B!tj,F!tj'4!tj,4!ue,!5r\$?5O2S?6!#_G&?7!t|4!sd&?6!#`:&?8Q><Q?7!#C9&!tO1C!tO,G!tO'9O2S?!#XA&?9!tR,!sH+;!tO$S?<!t%$!sQ'!sx%D!sx,H!sV'=!sj,!s:+>!sj&?Q?3i2R3H24!vN$R!vT%!:^v$S2H8!s6$SQ?8!u8'!ub+!tw$@!ue$;!ue$S?A!t`$!s:%>!s:&BQ?3!t%3!s{%!%j|'QfEO6i2T3H2!#aD$TQ>|Q>vQ>~Q!x[+!x3;C!9BF44G!|A$?!6,O$?!%J|+?DQ1fQ!s>'E!x7+F!x74!sZ&?E!x7+G!uR$F!x79D!tS6H!tS%H!t;%IO2S?J!tV'I!tV$!sA&!#rX$S?L!t0$J!x>0E!t#6I!t#%M!sd%N!sq$!s3&O!sq&P!w;1T!w;,Q?G!x84!tj$Q!uf$!#t[$S?R!tZ$!s:%O!s:&S!s{<f1!x8'!|}&?FQ!vO/?JQ!uT+?P!x9<E!z{,I!zg'T!x',T!{-,!sE+U!ug&VO2S?W!x54!sd&?U!u9&XO2S?Y!tX$W!x89F!tR,J!t3'ZO2S?[!tU'Z!tU,!sH+\!tU&]!t%$[!x10G!sx,K!sV'^!sj,!s:+_!sj&`!}I$U3H!6F+%U!|F3Q?Y!x14!tq$a!ub$\!ub&b!tZ$!s:%_!s:&c!x1'!s{4f3O6S?d!yK@?QQ!y/+?SQ!sT;!x|,fE!s0&TfLO6i2V3H2!tN%Vi2W3H2!6W~$W!sb+Ti2X3H2!#7b$X!s=+Wi2Y3H1!#4;$Y!s=+Xi2Z2H!t0%Zf2O5i2[3H19!s7$[i2\2H!#3V$\f<!sY&Yi2]3H17!s3$]f>O5i2^3H1!sk%^i2_3H1!sQ%_p+02GO5i2`3H1!#5u$`i2a3H1!u:%ap+02SO5i2b3H1!t8%bi2c3H1!uN%cp+02]O5i2d3H1!uK%di2e2H!tq%!8u6$!vU'i2f2H!tg%fp+03[!s?&Zi2g2H!s2%gfgO5i2h2H!t^%hi2i2H!t]%ifs!sX&\i2j2H!tR%j!s<+Q!s+$FfrO5Q=xe!#nXd!9,|&2o!9+v'!#l0;=y!#kx&O4O3fVO9Q5kQ=7Q=HQ!#kW8!#h4+p!#kW&!s9,!#kW+>3!#k@$?e!#k@&fO2S?fQ=zQ=}Q!#iL1>3O3S?g!s:,>3!s:&h!s:-4!s:$!s7-5!s736!s737!s738!s739!s73:!s7%!#gG2S?iO2S?jO2S?k!u9$AQ=zQ>BQ>EQ?k!s/$H!s8$IQ>J!s8$IQ!#]v$>LQ>M!s8$LQ!#[l$>PQ>S!s8$PQ!#XO-?k!#XO2?k!#XO2?k!#XO2?k!#XO+>YQ>[!t$$YQ!#Rg$>_Q>`!s8$_Q!#QP$>bQ>d!s8$bQ!#MH$>hQ>i!s8$hQ!#J_$>mQ>n!s8$mQ!#H^$>rQ>s!s8$rQ>uQ>vQ>yQ>|!s8$y!#>T+?kQ>~Q4WQ?gQ?jQ54Q?hQ?i!#D:%>3O2O!xG$!$::$!#:7'7Q?8Q?k!#Bq%?:Q?<!s5$:Q??Q!sS&!#@83!#A5%?@Q?A!sT$@Q?B!sT<!#@f0!s0$!#@_0!u1%!#;m'?k!#;m/?k!#;m%!t-0!#74:?k!#74&!sT:!#=29!tC;>vQ?WQ?Y!s8$!yH$?[Q?]!s5$[Q?`!t6'!#:4:?aQ?b!sT$aQ?c!sT<!#9e$m!uWPm!uWC!#9e0!s0$V!s+$!#9W,!s+$!#9P,!s+$!#9I,!s+$Zf2!s6&[!s+$!#96,!s+$]f>!s6&^!s+$!#8y&!s3$`!s+$!#8k&!s3$b!s+$!#8]&!s3$!#<&$!#8P0!s+$!#8J0!s+$gfg!s6&h!s+$!#88,!s+$!#828?e!#82g6R!#8&B?f!#8&/R!#8&%8Q=G!#8&8!#xh,!#8&&!s9-!#8&,!$H'$S?n!#8&&<O2S?oQ!#8&84O3S?p!#8&0!s:$q!#8&0!s:$r!#8,04!#8,24!#8,24!#8,24!#8,24!#8,2!-\d4S?sO2S?tO2S?uO2S?v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#803v!#800v!#80&pQ?u!s/$qQ?tQ54Q?rQ?s!#89&4!#89$O3S?w!{l%!#8;0v!#8;0v!#8;&!sS%!#8;Av!#8;&!sT:!#8;Dv!#8;0v!#6v0v!#8;&!t-/!#5b;v!#5b&!sT:!#8;:!tC:!#8;+v!#8;0v!#8;&!t6%!#8;Av!#8;&!sT:!#8;$x!uWPx!uWC!#8;~!#8;~!#8;yn!#8;h:!#8;Co!#8;/N!#8;%9Q=Fg02iiS?y!#8@6!#|`2Q68Q!8}^$!s@&p+02`O!8`g%!%O7%!uG3!8c{E!%P|86!%{R;!zX$z!%Q?,6!%dyH!%W^'kQ4uf1O2Q<g!$WK,;!%Vs'3!uj,!%PT$!%dd%S?{!#;B'!v;4!#;H+5!#;H%|Q2}Q!#;=85O3S?}!#;=0!s:$~!#;=05O3S@0!#;=0!s:$1!#;@05!#;@25!#;@25!#;@25!#;@25!#;@1S@!s'$3O2S@4O2S@5O2S@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C2@6!#;C/@6!#;C&}Q@5!s/$~Q@4Q4WQ@0Q@3Q54Q@1Q@2!#;L&5!#;L&O3S@!#VE$!#;N0@6!#;N/@6!#;N%!sS&!#;N@@6!#;N%!sT;!#;NC!uG%!#:1'@6!#:1/@6!#:1%!t-0!#8u:@6!#8u%!sT;!#;N9!tC;!#;N'@6!#;N/@6!#;N%!t6&!#;N@@6!#;N%!sT;f3O6S@8!uWP8!uWC!#;N~!#;N~!#;Ny|eQ?{O4O3fJO;Q5kQ=:Q=EQ4QQ!#:7'`p+03bp!$eT8!#:7+u!#7\+XO!8w1_6!#9UNS@9Q12Q4u!#9H1S@:f0!tu+f1!ta'S@;p+03]f!%^d5!#9?,6!#9?$@<Q4QQ!$8N'>>O2S@=Q>A!#9J06O3S@>!#9J0!s:$?!#9J0!s:$@!#9J0!s:$A!#9J0!s:$B!#9M06!#9M26!#9M26!#9M2!-~#0S@CO2S@DO2S@EO2S@FO2S@GO2S@HQ@!6dP$!$GC9!:&P$@IO1S@J!$9C@eQ1dQ@IO1O2S@K!#nL'@KQ@JO2S@L!#zX9!sR'@L!$9<-@MQ!$GC-d!$GC:@NQ>HQ@HQ@N!$%$-3e!$D3IkO3S@O!$D35e!$2C=@OO!$D3Ke!$D38!tF$P!$,423e!$+L+!sD9!$&W&!sD'!sA-!$%x&!sA%!#?:-!{/$!$D34g!$D35@RQ>K!vn$R!sO/!$Co3@SQ!$Co'h!$Co7@TQ>N!sp$TQ!$Bx-j!$7e<!$Bx+j!$Bx?@U!}P-TO2S@VQ>W!t:$V!{42p+040O1O1S@W!z~Al!#t,+!:c8%S@X!{,,XQ@WO2S@Y!{,;!sR&@Y!{,0ZQ!#BK+H!#BK3H!#BK3H!#BK3H!$AC54!{D>>\!$A3%@[Q>^!v3$[!y\/45!$:]I;!$:]A!s{3!$7@6;O3S@\!{/345!{M-!sD8!{M+\!$3d05!{M-\!{M/S@]Q!$>c-7!$>c=@^Q>a!v7$^!$>>+8!$>>=@_!wD08!v_J>!$>>B@`Q>f!tW$`Q1!#lZ$iO2S@!$?U0:!vy,!$8e$S@bQ>k!s^$b!s^$mQ>nO2S@c!s^0<!$;B,o!s^%dQ>p!s^$d!s^$rQ>sO2S@e!s^0>!$9#,!$6;$@fQ>u!s^$f!sM,?!$6r8EO3!sZ%gQ!$6j=F!#9N$hO1S@i!$52$@j!}Q;!$3F$@h!}J%!$z^+@kQ@!vN$l!}J;!sR&@l!$5'+@m!u?$j!tl,?5!tO&nQ1o!#Iz$O2S@o!sN$nfgfPO1!$~<'4B!yo64f<fQO1!y`&C!z97Q4WQ@>Q@G!s/$?Q@F!s/$@Q@E!s/$AQ@DQ54Q@BQ@C!#Kq&6!#Kq+O3S@!9{T$R!s+$!#D=$QQ@o!u?$!#qO$<O2S@q!s4$@Q?AO2S@r!u<$qQ!$'J1?=O2S@sQ??!sF$sQ?VfjfS!u_/!%R}7f?fT!u_+F!u_8!tu&U!tu%S@t!tx$!#ML4@rQ!$&{2!tc$uQ?B!tc$uQ?XQ!se;!#M]7@mQ>vQ@nQ!x''!v:'JQ?LO2S@!s4%QQ?RO2S@w!sK$v!v:4NO2S@xQ?P!sF$xQ!$,{-F!$3-5J!{3%yO1O!{R$!s0%S@z!$-#$@{!u<1!#L:-@w!u{4!tL$|Q?S!tL$|!z~$z!$,m$@}!sp<!#O/,!y%%@vQ!uW/!uF/@{!v6'[Q?]O2S@~!s4$aQ?bO2SA0!sN$~!v64^O2SA1Q?`Q@HQA1!v60H!#<++L!#<+$!#<n+!s7&SA2!v/%A3fmfV!z&/!%W#7fBfW!z&+I!z&:i2k3H2!&3`$k!z1&A!$'z$!#Q;4A0!w44!uJ$5Q?c!uJ$5Q1lQA2!w4%A6Q!sp;f3O6SA7!xC@!x2/@}QA!#T0C!#QW~!#QWDH!s9&!#QW,T!s9&!#QW,^!s9&!#QW,e!u@'!s+$!$,[$!s9&!#QW&h!s6&!#QW&t!s6&!#QW&!s6'!#QW&sO5Q@<eQ@;O4O3fGf0O1O;i2l2Hi!sI$lQ5kQ=;Q=DQ3?!#Qg9!#=d2!#dWYP!&=~+P!9HBF1l!:?l%!9d|1f!:Iz+p+02O!#S0'@9Q!#Qh$!tv&!#Qh,A8p!#Qh&!uD4!#Qh+7!#Qh$A9Q3?!z7$!#Q]47O3SA:!#Q]0!s:$;!#Q]0!s:$<!#Q]0!s:$=!#Q]0!s:$>!#Q]0!s:$?!#Q`07!#Q`27!#Q`2!/AR-SA@O2SAAO2SABO2SACO2SADO2SAEO2SAFQ@=Q!#P#$!#O]$AFQ@NQ!#LM$!#L#$AFQ@RQ!#Kc$!#KG$AFQ@TQ!#JP$!#JE$AFQ@VQ!#Hh-AF!#Hh2AF!#Hh2AF!#Hh2AF!#Hh+!#H:$AFQ@[Q!#E`$!#E;$AFQ@^Q!#Dn$!#Ct$AFQ@`Q!#Ci$!#CN$AFQ@bQ!#CC$!#C$$AFQ@dQ!#Bu$!#BZ$AFQ@fQ!#B2$@jQ@m!s8$j!#;5+AFQ@nfc!#@:3!#FR34f;!#@:0!#Ft4Q4WQA:QAE!s/$;QAD!s/$<QAC!s/$=QAB!s/$>QAAQ54QA?QA@!#@C&7!#@C-O3SAG!#@E;@qQ@r!u1$q!ua$sQ??!s5$sQ?Vff!#?v3!uC6>!#?v0!uC6!tN&!#?v&A!&@i$!#?v:!#?e$AF!#?e%!sT;!#?eC!wV$!#<v+AF!#<v/AF!#<v%!t-0!#9::AF!#9:&!sT:!#>;9!tC;>vQ@~QA0!s8$~Q=zQ!#=l$AFQA1QA3fi!#=43!w@6A!#=40!w@=!#=,'!&D}$!#=,:!#<t$AFQA5QA6Q!sT;!#<i$J!vUPJ!vUC!#<i~!#<i~!#<ixA9eQA8O4O3fC!#<i$!sC$!#<c$<Q=C!$3t8<aQ<bp!#wR%!s3$!#:C,8!#:C%K!$3h%<bO2SALQ!#wQ88O3SAM!#:N0!s:$N!#:N0!s:$O!#:N0!s:$P!#:N0!s:$Q!#:N0!s:$R!#:N0!s:$S!#:Q08!#:Q28!#:Q'SATO2SAUO2SAVO2SAWO2SAXO2SAYO2SAZO2SA[!#wc2A[!#wc2A[!#wc2A[!#wc2A[!#wc2A[!#:T3[!#:T3[!#:T3[!#wc2A[!#wc2A[!#wc2A[!#wc2A[!#wc2A[!#wc2A[!#wc2A[!#wc/A[!#wc%AMQAZ!s/$NQAY!s/$OQAX!s/$PQAW!s/$QQAV!s/$RQAUQ54QASQAT!#9n&8!#9n0O3SA!{K%!#x+0A[!#x+/A[!#x+%!sS&!#8f4!#x+-A[!#x+%!sT;!#x+C!uh%!#vg'A[!#vg/A[!#vg%!t-0!#uS:A[!#uS%!sT;!#x+9!tC;!#x+'A[!#x+/A[!#x+%!t6&!#x+@A[!#x+%!sT;!#7h$]!uWP]!uWC!#x+~!#x+~!#x+xAK!$Vum<b!$VuDAL!$4\/>!$4\%=Q=B!#8{9cQ3j!#8{'cQ3j!#8{,9!#8{%^!#8{%3jO2SA_Q!#8{89O3SA`!#8{0!s:$a!#8{0!s:$b!#8{0!s:$c!#8{0!s:$d!#8{0!s:$e!#8{0!s:$f!#8{0!s:$g!#8~0!/aj&SAhO2SAiO2SA!uG$kO2SAlO2SAmO2SAnO2SAoO2SAp!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%3p!#9%0p!#9%&`QAo!s/$aQAn!s/$bQAm!s/$cQAl!s/$dQAk!s/$eQAj!s/$fQAiQ54QAgQAh!#92&9!#922O3SAq!|e%!#940p!#940p!#94&!sS%!#94Ap!#94&!sT:!#94Dp!#940p!#7o0p!#94&!t-/!#6[;p!#6[&!sT:!#94:!tC:!#94+p!#940p!#94&!t6%!#94Ap!#94&!sT:!#94$r!uWPr!uWC!#94~!#94~!#94y^!#94g!4{u,!#9+:_!#9+/:!#9+%>Q=AQ!$F]7<dQ<e!%fw|!7{p1!s/$!9tR+!s$3SAs!#;_D!$$3$As!%XX1mQ<dO2!#=;ne!tZE!#N8%eO2SAt!t]'SAu!#<u'!v|%!#<u':!#<u%vQAtQ!#<j8:O3SAw!#<j0!s:$x!#<j0!s:$y!#<j0!s:$z!#<j0!s:${!#<j0!s:$|!#<j0!s:$}!#<j0!s:$~!#<j0:O3SB0!#<m$B1O2SB2O2SB3O2SB4O2SB5O2SB6O2SB7O2SB8O2SB9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m2B9!#<m/B9!#<m&wQB8!s/$xQB7!s/$yQB6!s/$zQB5!s/${QB4!s/$|QB!#b5$}QB2!s/$~QB1Q54Q!wd$!#<v&:!#<v4O3SB!#j}$!#<x0B9!#<x/B9!#<x%!sS&!#<x@B9!#<x%!sT;!#<xC!u~%!#;['B9!#;[/B9!#;[%!t-0!#:G:B9!#:G%!sT;!#<x9!tC;!#<x'B9!#<x/B9!#<x%!t6&!#<x@B9!#<x%!sT;f3O6SB;!uWP;!uWC!#<x~!#<x~!#<xyveQAuO4O3f6!$H4%?Q=@g02kGQ1c!#u%Y!#9J>6N!'OH9!srV5SQ5!8XF7!'BrVO!'B:/8HO3SB!-#LHB<Q5K!8TV/9JO1!'Br/!#x#I6P!'PZ'2!8Xf%!$37$m!8`O$1bO2SB=!;Ar$B=!<cH+!t?$2O!'5Y7f0!+QP-!;[5$A!$]T&!t1+<^Q4z!;Bs%z!t#,3cO1O2SB>O2SB?!&1U-!#{R-!&2u/p+03]p+03ZQ4zQ4w!sA'O1SB@Q!%}?5!%Es+4zQB@O2SBA!%}?4!sL&BA!%}?6!sC,!%}?D!so-!%}?$BBQ!%}?>!t&-!%}?,BCQ!%}?;!sX-!%>r$BD!sM-p!sM6!%?e$BE!sM-m!sG/!%}<%BF!sG'!%{e$z!&DA-B@!&DA$BGO2SBH!sP4mO3Q!sB%IQ!%}GMz!&D92B@!&D-;O2SBJ!sb1zO3SBK!tq-!:ki'BLO2SBMO2SBNO2SBOO2SBPO2SBQO2SBRO2SBSO2SBTO2SBUO2SBVO2SBW!%}n'BWQ4WQBBQBV!s8'U!s8$CQBT!s8'S!s8$DQBR!s/$EQBQ!s/$FQBP!s/$HQBO!s/$IQBN!s/$JQBMQ5kQBKQBL!%}w&z!&2V+!89B&!&AE>!$ipr!#4k@!#K4:!s%@8o!#K@:!#KH'BXO2!#6b0!$k&/!$-0D!s+$!$k&,1lQBXf0!'eX$!$-@1!$k1'B?Q4z!'Pf+!vis?z!vlBI!#7v23c!#7v/!'buH!;?W$!:RnK!vH2f1!;:E$B>!#4v$lQ5Y!:Rn3!vP+!vu$!zb%!vX/!#3D%!'aT'i2m2Hr!sB$mp+03X!:k?-!s$/!&W`,`O2ei2n3DJS!s_$ni2o3Stk!t~$oi2p2N!%?G$p!&IfBi2q2Z!%A#$q!sREr2Z!$da$r!sREs2Z!$:\$s!:m<1!sR6t2Z!#C}$t!sREu2Z!#Aj$u!sREv2Z!$<{$v!sREw2Z!%C1$w!sREx2Z!#6\$x!sREy2Z!wR%y!sREz2G!s~%z!sRE{2G!s~%{!sR=!yI,!'EH%=!#=y,!;[5'Q!;X0$4M!#95%+02lf1f<!s~%!#9>%!;BC'L!st$!sW&3SBYeQBY!t%/!;`w&!t/-3E!t#/;!t#A!;a_-SBZeQBZ!t,-!%E>'!t,-2g!t,/:!t,@!&/G-3SB[eQB[!t,/k!t,6p!t,/9!t,A!&3@,3SB\eQB\!v;/^!t,6{!t,/8!v;A!$^r5B]eQB]!t3/x!t36u!t3/7!t3A!&2:,3SB^eQB^!t,-4N!yR2!;e+$!yR06!t/@!;e]%SB_eQB_efh!;eg&5^!zi%3eg02lkp+02np+030p!:q<&!s:$hQ1mQ2K!#F651!&DO+!sI$O2SB!&DO4!sL'B!&DO6!sC-!#F6C!so/!#F6%!&DO?!t&/!#F6-!&DO<!sX/!#F6%!&DO6!sM/!#F6%!&DO0!sG-!#F6&e!#Ed/!&QC$!+jr'K!#F6%fO2!sM4mO3Q!s?'!'nvJm!#F022K!#F0=!s_1z!te0!&c-+!s$%SBgO2SBhO2SBiO2SBjO2SBkO2SBlO2SBmO2SBn!#Ev+nQ4WQBaQBm!s8'l!s8$bQBk!s8'j!s8$cQBi!s/$dQBhQ54QBeQBg!#f=D!#RH\O!#R:G!#Ro%OQ5S!+,'%!;Y++!#g-;Be!#k='!#G@5f2O6Q!;oT$!;S;%2i!;oZ+!'WT&!$k,$0!#448!y;$!$kw'1!$kwF1!$dm<O2SBpQ1kQBoQBp!'$J$!sZ$!&?963!tI04!tIG4!tI?!su05!$g;=Bq!sx,5!sx=SBr!v],4!u7;BqQBrO2!''-&!sT%7!uCG!$hU>BsQ5k!ss,!vZB8!uc?tQBsO2g02nNSBup!'lK&!s|6!wo$f5O6Q5kQ!s^$Q4QQ!sZ%9!t6:p+033f2f0O!#aN&lQ3?!s[2!u]3!s[%1!s[/!;3v$|2A!#CT$|i2}2A!#3`$}!#A`'!#F4;~2A!#B4$~!sR=Q4ReOPi308bm_awin!sd$30i317bm_inv!s7%1i326bm_rt!s6%2i33!sY$rrs!s8%3i34:bm_map_c!s:&4i359!s:&!;5~$35i36!s9'W!s9%6i37!s9'S!s9%7i38!s9'Z!s9%8i39!s9'N!s9%9i3:!s9'f!s9%:i3;6bm_sh!s6%;i3<6bm_fr!s6%<i3=8bm_tab!tr&=i3>6bm_z!s6&>i3?!uq%p!s7%?i3@7bm_ctx!s7%@i3A9!sH$rng!s9%Ai3B7bm_pu!v>&Bi3C8bm_nex!s8&Ci3D6!s\$!s6%Di3E7bm_!w:+Ei3F:!s7%dow!s:%Fi3G9bm_whave!s9%Gi3H!s9$siz!s9&Hi3I8bm_las!t;&Ii3J8bm_mod!sJ&Ji3K7bm_rod!s7%KfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!941'Li3L!xz$odi3M7!t5&i3N7!tR&i3O8!tp'i3P8!u7'i3Q9!uW+i3R6!s3%i3S5!v7$i3T7!vR&i3U6!vn%i3V8!w3'i3W6!wP%i3X!vk%pi3Y5!x,$i3Z7!xH&i3[5!xc$i3\5!x|$i3]8!y@'i3^!s2'Ni3_!s2'Zi3`!s2'Si3a!s2'Wi3b!s2'Ci3c!z0'csi3d7!{j&i3e5!|,$i3f!tg%vi3g7!|c&n4!}'$!}2&L113L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_13`13a13b13c13d13e13f13gi3h5Sarrs!xL$hi3i5Stab!s5%i!~`'1!#34:3j4Sw!:da$3j!#NpC3k3Swp!sS$k!sSEl3Swh!sS$l!sSEm3Sw!u'%m!sSEn5Slast!sU$n!sUEo5Smode!sU$o!sU=!<gG6ap+01`p+01_!<\a$]p+01[O4ei3p3Fa2!s{$pi3q3Fa1!s3$!#W'?2!t_$r4CNF3!sT$ri3s4CNF!so%s!#8,C3t4CNF!t8%t!t8C!sZ$>i3u3CN!t=%u!t/Ev3CN!t\%v!sSEw3C!#ZF$3!#Vr?!um%x3CI!tU%xi3y3CI!t5%y!t5Ez3CI!t5%z!v|E{3CW!t5%{i3|3CW!t5%|!t5E}3CW!t5%}!t5E~3CC!t5%~i403CC!t5$40!t5D413CC!t5$41!t5D423CS!t5$42i433CS!t5%3!t5E43CS!t5%4!wbD453C!#\'$45i463C!#[d$46!t5E73C!#[e$47!uDE84Csp4!sT$8i494Csp!tD%9!t7E:4Cs!+Mj$4:!sTE;4Cs!9W>$4!#ZL%!+f%'!tf6<2Ch!sR$<i4=2Cs!s2$=i4>2Cc!s2$>i4?2Ct!s2$?i4@4Cmsg!s4$@i4A4Cinp!s4$Ai4B4Cs!%}E$4Bi4C3Cn8!s3$Ci4D4Hrn!s]%Di4E3C!#6y$4Ei4F3Cnx!s3$Fi4G4Cpu!t;%Gi4H2S!~%$4Hi4I4Hs!#dT$4Ii4J2DJ!s2$Ji4K4Hinv!s4$Ki4L2HG!s2$Li4M2HA!s2$Mi4N2HM!s2$Ni4O1C!s1$Oi4P1!t0%Pi4Q2M'!s2$Qi4R1!sS%Ri4S3I0!s>%Si4T2I!w/$4Ti4U2o!s>%Ui4V2i!s2%Vi4W2w!s2%Wi4X1b!s1$Xo").
Qed.

  (** the core: a change that misses every range IBMEM reads but `next`'s slot, the ctx's in_n / served cells, the
      state block and the window; a new walk state w' (any model state, the same put) and in() state i', with the
      state block / window (ib_sfields), the input facts and in()'s cells stated for them; the callees' stack's
      shadow given anew *)
  Lemma ibmem_gen3 : forall (b : ibst) (w' : iw) (i' : ZArmsGen.ib_inst) (I0 I0' : Z) (M M' : word -> option byte)
                            (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_sw a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    ib_sfields (w_s w') M' -> cell s6a_segs M' (FA + 328) 8 (W + ir_put (w_r w')) ->
    cell s6a_segs M' (NF + 32) 8 (I0' + ir_next (w_r w')) ->
    cells s6a_segs M' (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    (0 <= ir_have (w_r w')
     /\ (ir_have (w_r w') = 0
         \/ (NIN <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= NIN + NN)
         \/ (INP <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= INP + INN))) ->
    cell s6a_segs M' (CP + 8) 4 (zlength (snd i')) -> cell s6a_segs M' (CP + 12) 4 (if fst i' then 1 else 0) ->
    (fst i' = false -> zlength (snd i') = INN /\ cells s6a_segs M' INP 1 1 INN (arr_get (arr_of_list (snd i')))) ->
    (exists ma, cell s6a_segs M' (ZP + 48) 8 ma) ->
    IBMEM v (mkB w' i' (b_o b)) I0' M'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbMem6a ()) [] "#&enp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g001Ig002dS10g005KS11Q11g005iS12g006LS13g006jS14Q!s%1g007OS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0084Q12Q13Q17!sY%=O1S1>pB1000S1?Q1?g008Vg009ap,1vO1g00;=S1@p,1vf8f5f3O4g00<Yf2f4f3O3Q!t$$=fS1Ag00>?S1BQ1>f6f0!sc$>YS1CQ!t7%DO3O1Q1AQ!sI'1O1Q!s<%!tQ%i201xpB1120g00?;g00@DS1Ef5O2Q!v7&2ooS1Ff1f0O2g00CES1Gf8f2f1O3!sl'11n!sl$1i221a!s1$2g00DUQ1Ef7g00El!uT+GG!uG$Hcg00JJf=O1f8!t$$KdS1HQ1Ef9g00LlS!wo$MIg00NcS1J!sg%O1S1Kg00P=S1L!w^/P[S1M!s7'!s/%!wm&NO1S1OO1S1PO1!s$+2S1Qg00Q@S1RQ!s%7g00Q_S1S!sX'S1T!s1,UQ!tl$R>!uM+SWg00U4S1Vf>!t/%O5Q!uF%:!sS%VN!sS%Q1LQ!yC%WO2S1XQ!st$f<g00WhS1YQ1Vf?!si'g00YFS1ZQ1Ef;Q1If=Q!sH%@!sH%!ss$5O1!u&$S!tX$ZOS1[!sI+!{C%[mS1\!s1%]Eg00^dfA!sD%I!sv&!s5$S1]f0O2O3i231jpB0123O7g00`>S1^g00`YS1_g00a5S1`Q!t5%!s`&a!x3$aSS1b!z-$1Q1aQ1`O3Q1bQ1^Q!s^%mS1c!u}'If>Q1]O2S1dO2Q1_!t[$dQ1aO2S1e!s4$c!v~+cH!xo&2S1fO2O2!sz+dbS1g!sz'!sp'!se%g!se+f=S1h!sh,iO2!s$'!wk&=!wk%gXS1j!wn-!~=$kO2S1lQ1Tg00i2S1m!vh%jJS1ng00jgS1og00kGS1pQ11O1fAO3!xo->!t[$!s}/!ze+5!yh'q!tg%rQ1TQ1o!t/%kgS1s!s4$!s}&BO3!x_,`n010!s#$20000O5!w=$oQ!sY1CO3g00lDO3!vO$!w_%m!s+$n!sN/DO3S1tO2Q!vE+3Q!z5%@!vf+!z'3!sR+Q!ys'ldQ1t!zx$7O2!~|%g00n@S1u!#3V$!v0&A!w4%nZS1v!v54qO1S1wO1S1xO1S1yO2Q1Uf0O5i242ma!zU$4O2g01?4p,1vf?!x|$g0188S1zQ1`!w3+O2S1{!uo$z!wJ1yO2S1|g018TS1}!tK'!#38%~!s6$M!s%1!sB%20!ww&2!#3K$22O2S23!vw%g0191!t3-kO2!{h$S24O2S25!zs&{Q25Q!#80$g019QS26Q10g0046S27fHfGg01eFS28Q10Q27fIO3O5fEfCO4f0!sf'^Q23Q24!so&Q!sj$Q27fLfKQ!s`+M!s`$IfG!s`$!sW$g031T!vU$PfMfKfGO!ss$!w^%K!u4-U!xf+!sH2l!zb$!yZ5g01d1S29!tJ&PO3S2:!{o'!sf-!{J,!zj1Q2:!{FB!sk-!|_28O1S2;O2S2<Q1Ug0104S2=!v#,!t[$>!uA4!sl2wO1S2?O2S2@!sl%1HS2AQ!s_BWO2S2B!~}$12\S2C!sW+!t5:4Q!#:%$S2DO2S2E!t:%42S2F!sa&!#4M+!yJ&!sp$L!wdDL!wd=Q!w_+QO3S2G!w_3L!w_?G!w_JLQ!wF$Q!wA/!t=$H!tv3!w$$Q2AQ!sA6BQ1TQ2C!sA+!s>'E!sY$F!s>&!v@/!{j2QfP!tN,R!{j$NfL!|L%!ss$N!vhDO!vhGTO3S2I!vh3O!vh?I!vhJO!vh6!t=$J!tv3!vh,!sA5!vh+J!vh-O!vh-J!vh3!sc'P!uvGUO3S2K!uv3P!uv?K!uvJP!uv6!t=$L!u[1P!uv-!sA5!uv+L!uv-P!uv-L!uv/!y^4UfT!tL,V!y^$RfP!y^-R!vDGWO3!vA3S!vA?!s^'XO3!vKJS!vK6XO3S2M!v01S!vK-!sA5!vK+M!vK-S!vK-M!vK1!sa'T!uCGY!uCLT!uC6YO3S2N!u$1T!uC-!sA5!uC+N!uC-T!uC-N!uC,!xf4YfX!tJ,Z!xf$VfT!xf-V!uiG[!uiLW!ui6\O3S2O!uN1W!ui-!sA5!ui+O!ui-W!ui-O!ui/!s_'X!tJ6]O3S2P!t/1X!tJ-!sA5!tJ+P!tJ-X!tJ-P!tJ'!w34]f\!tH,^!w3$ZfX!w3-Z!tp6_O3!tR1[!tm-!sK'`O3S2Q!sN4!tz+Q!tz-[!tz-Q!tz,!s]'\!t,6aO3S2R!t,1\!t,-R!t,-\!t,-!s>$!v#6af`!t',b!v#$^f\!v#-^!tS6c!v#3_!tP-!sK'dO3S2S!t]-_!t]-S!t]'!sh'`!sh6eO3S2T!sh-`!sh-!s>&!uE2efd!sf,f!uE$bf`!uE-b!t66g!uE'!sH$c!t3-!sH'h!sH'!#R9%A_!#WB$S2Uf_f2f1g02i0S2VQ1_Q!#Q['k!#BN$WO2S2XQ!#QY'2W!#QY0Q!#QT-h!#Ry%!sb$O2S2YO!#Q]&2YQ!sr%ZQ!#QD-!#M@+!sR'2ZQ!#P{+!t5$b!t;-Kf2!sy'f2f!t2$[Q1Q!sw/IQ1K!#M2,!#PG'OO!#Wr+!s_$\!sr'2[!s\7!#L6'N!s_0!sa$]!~r-!tA8x!sT/^!t7/!#Z5&!uV'g023OS2_!u[-IQ!#OJ54Q!#M`&!s{%`!u42!sX/:O1S2aO2S2b!vd'!t/&!t2+!#CS%!sk/l!uI-2<!s@/|!wT,!tw0g!sk5i!w}+!y40!sI/f!sI2!u@0!w~2!s%;M!#]I&!wl+w!wl2!s$:S2c!tM/BQ11f2g023lS2dO!#QM%f1Q1kO3S2e!sP65CS2fO3Q!sC+!#TW'!s/+^g026Zg027!s6%1O2g027Q!s3%!}4$4g0281O3S2g!t,$zQ1`!}K%h!t=,4g029YS2if1!#V]$!s<$3g02;2S2jg02;R!~&%O1S2kO3!wn%i253lenpB0125O2i261P!s3$6!xN&!uB%Q2iQ1XO1S2l!uo/!#<l$!sr'!s$7Q!~o/!#34$l!vz%m!~{>i!~{&!sQ$O2S2nO!~{+nQ2mO2S2o!~{;!sR&2o!~{-g02iMS2p!#3$24!s~'f4f3O2S2q!#3$02\!sI'2qQ!~%22^!sB-!}b1S2r!{g32`!sp/!|z$S2s!|}?!t'-!|}$S2tQ2_O!|i=!sW-!|i;!sI-!|i5!tn-!{_54Q!{Z-3!{Z&u!sK5!{U$!s>'!{U6Q!{'%!zy/6Q!zt25Q!z_,!zX'!zS54Q!zK-3!zK=S2v!s1,w!v\$!wd-!wJ22t!wv'<!vK/!#5+&!sq,O2Q2rQ2p!{A0n!{A%x!#]/%yQ!{D8k!{D&n!{D'zO!{D+zQ2xO2S2{!{D;!sR&2{!{D+S2|!yW'!{@-5!sz'f5f4O2S2}!{@4!sI&2}!{@6!sB,!#9|3!{=3!sm-!#99C!s}-!#991!s@-!#99B!sQ-!{N;!sI-!{N5!u#-!{N55!{N/4!{N&~!sK5!{N$!s>'!{NI7!{N36!{NH5!{N/4!#6sFS30Q2yQ!#5E%!y$'!s{$!y$$6f5O2S31!y$4!sI&31!y$+S3!y'-!sE,!y'/S3!#7l$bQ32Q33O!y:7!t#-!#5Q$34!y=?!t7-!#5Q$35!y@,!sC-!y@C!sQ-!y@;!sI-!y@5!u,-!y@56!y@/5!y@%36!sK5fO3Q!s>+!y@I8!y@37!y@H6!y@/5!#5h=37!s3/8Q32!yC$!y@'7O!y@'7f6O2S39!y@&S3:!yC,!sL&39!yC&S3;!x<'bQ3:Q3;O!yR-7O2S3<!sW&!yU,S3=O!#3]8!t,-!yI&>!yI?!sU,!yI'?!yI,!sC-!yIC!sQ-!yI;!sI-!yI5!u,-!yI57!yI/6!yI&@!sK5!yI$!s>'!yII9!yI38!yIH7!yI/6!yI?A!s3/BQ3:Q!#Ol%Kf8O2S3C!s3$If8!xY%D!yI$S3E!y&,1^Q3CQ3E!y,,\!sa%F!vP$D!y^$S3GO!#4B,^f8!vo&D!yL0HO!yL9!sv$I!sv'bO2S3J!sO0!yO4!t--!yO&K!yO,!sC-!yOC!sQ-!yO;!sI-!yO5!sC,!yO68!yO/7!yO&L!sK5!yO$!s>'!yOI:!yO39!yOH8!yO/7!yO?M!s3/NQ!y?+9!ws%O!y?&Pg02<fS3Q!wm1Kf:O2S3R!s[&:f9O2S3S!s[&TO2S3U!ye,!sR$!zU$3S!ye&WO2S3XO2S3Y!yk,:!w3&S!#:h1ZO2S3[!yn6!t#$\!t#'!yn$!t+$^!yq?!t4-!yq&_!yq,!sC-!yqC!sQ-!yq;!sI-!yq5!sC,!yq6:!yq/9!yq&`!sK5!yq$`!yqP<!yq3;!yqH:!yq/9!yq;S3aO2S3!#8j%cO2S3dO2S3eQ3QQ3YQ3Z!s/$UQ3Xg02JYS3fQ3RQ3T!#SZ$O3O3O3i272H3!tQ$7i282H1!s2$8!$%G$92H!tm%9Q3;Q2VQ3FQ3GQ3NQ!#4a%O!yz&g!t9$[Q!tK-g0235S3h!tP%Q3fQ3VQ3W!tK/!tE%!t?,!t9%f0O6!s:%Q33!tC$<Q3=Q3B!s/$HQ!|/59O2Q3PO!#6T,!s8$g!v8%i!{\,!|I$j!u0&!#6L-kO2S3lO2S3m!{b69!yU&O!{_&nO!#6O?!sU,!{\'o!{\,!sC-!{\C!sQ-!{\;!sI-!{\5!u,-!{\59!{\/8!{\&p!sK5!{\$p!{\P;!{\3:!{\H9!{\/8!#6O>q!s1,rQ3hQ3iQ3l!yx$jQ3k!yx,!yv-9!yv+8f1O6i2:1H!s5$:Q2|Q2p!#I1$Q!#D92!#Qk,m!#Qk%p!#Qk%3s!v}%1IQ3s!#R]%!sB+t!wV&S3u!xD2Q!s^'3t!xE&S3v!{C$u!#?6&!tC-n!tC&q!t#'wO2S3x!tF'w!tF&!sE+y!tF$S3z!}Z$!sN'1Ifo!so&r!sP'{!sa&!s7+|!sa&}!v+$!}j$1b!~2%O2S3~Q3U!#A#+;O2S40!t,%f;f:O2S4!#Md$S42!{|'!y_$40Q4!#@],\!sa%3Q1_Q4!#M|$S44O!#A#/;!v?%41!#T%D!ss$5!ss'bO2S46O!}S@!sX$7!t-'lO2S48O2S49!s{'<!tN/!}YC!sQ-!x:%4:!}\6!sL-!}\5!sC,!}\6;!}\/:!}\%4;!sK5fO3Q!s>+!}\I=!}\3<!}\H;!}\/:!}\9S4<!s,%=!s:/>Q!yH+!w&$S4?!yH&@!#7z5=O2S4A!sV&=f<O2S4B!sV&CO2S4D!yi,!sR$E!vd$B!yi&FO2S4GO2S4H!yo,=!w1&B!#A'04IO2S4J!yu6!t#$K!t#'!yu$LO2S4M!yx?!s[$N!t7'!yx$OO2S4P!yx,!tW-!yx$S4!uN$R!y~<!sW-iO2S4SO!#8\6!tH$T!sO'fO2S4U!z+2!so,!z+%S4V!yb0=!z//<!z/&W!z/2=!z/&W!z/P?!z/3>!z/H=!z//<!z/5S4X!s/'YO2S4ZO2S4[O2S4\O2S4!x|$^Q3QQ4HQ4I!s/$DQ4GQ3fQ4AQ4C!#AD0;2H4!tR$;!#?}2Q3XQ2VQ43Q44Q4>Q!#4r%?!z/&_!t$$JQ!t:0h!t:-EQ4F!#A33!t44f3O6S4`!#:X,:!tQ/v!#7%&!#9D'wO2S4aQ1_Q3y!y3&bQ3NQ!s:&|!s:&cQ!s{;f1!#BM@!#;S43{O2Q3}O2S4d!zg2!sB%4cO2S4eQ1bQ3mQ3rO2S4fQ4d!#;#5p!#:6%s!#9}%4gO2S4h!sM$IQ4g!#:D%!sE+i!{>$Q3~Q!sK+1Ifq!sl&t!sM%!s[&!s4&S4j!s[&!#3k3<O2Q4@O!#:<,!s8$_!ye%k!s='^!#4,$l!x_&!#Dg,4mO2S4nO2S4o!#3F5<!||&?!#3C%!#A~%!#3@:!sU,!#3=$qO2S4r!su'<!sF/!#:7B!u#$s!sT'!xq$t!#3:7!sz-!#@@$4u!#37/!u9-!#:=4<!#34-;!#34%v!sK5fO3Q!s>+!#34H>!#342=!#34G<!#34-;!#:=6S4w!s/'x!s:,y!}c$kQ4n!}c$lQ4mf4f3!}c%S4z!}d-!|J,8Q4e!}G3!{#%{!vR$i!w@$!zk$!s7%j!s7%!su;f3!}A&!#F27!sT&!s0'9Q2wQ2pQ2yQ2|Q!#ig'!x|%!#h+135!#v7$!#c}&S4|Q38Q2_g02TBS4}Q3Bf0!vn&8Q4!#G8$!#bM03?!sj&A!sh%~Q3BQ3>Q2VQ3IQ3JQ3N!s/$nQ3h!#Oq&hQ2_Q3dQ3QQ3^Q3cQ3fQ3\Q3]!#OlDQ4~!uE,1bQ3K!tM&MO2S50Q3NQ2_Q4}Q4f!u0-50!#lc%3o!sU$S51Q3qQ4fQ51!uJ$_!t`$~!s/$VQ47Q48Q4>!s/$q!xq$!#7h$!u/$4]!s8$MQ4\!s8'[Q3QQ4RQ4Z!s/$PQ4Q!yF$NQ4O!uJ/!uP4!x:-!u-'>!u-,S52!#RT'9Q3q!up&3aQ3~Q52Q3aQ2pQ4:Q4<!t|$:!u3$sQ4tQ1bQ4oQ4yO2S53!s:$SQ3hQ!#5?1>!}|%1If>f=O2S54!#oa3!sI&54!#uc5!sB,!#}}155Q!#5L4!sp-!#WC$56Q!#5L=>O2S57!t-'lO2S58!tK,<!tK/!#5L%S59Q!#5O:!st$:!sW'iO2S5;O2S5<Q!#5R4!t$-fO2S5=!#5x/!u?$S5>!uB'cO2S5?!#531>!#5X-=!#5X$5@O2S5A!sN3fO3Q5!#iJP@!#5[2?!#5[G>!#5[-=!#5[2S5B!s/'CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5I!{\&5HQ3hQ56Q5G!s8'F!s8$9Q5E!s8'DQ3QQ5<Q5CQ3fQ5:Q5;!{w5!~K=<!{G$uQ4wQ53Q4u!{G$TQ4U!{G$JQ4^O2S5JQ4TQ5=!{G6?!{G+?!w}%K!{G4!sI&5K!{G6!sB,!{G3L!{G6!sp-!{G&!#J/?!t'-!{D$N!{D/!sC-!{D+O!{D<?O2S5P!sW'!{D$QO2S5R!{D6!sR$S!sR'!{G$TO2S5U!{J0!uB-!{G$V!{G2?!{G$S5W!yr+!{J%X!sN5!{G$XO2S5Y!{JNA!{J3@!{JH?!{J/>!{J1S5Z!vi'[O2S5\O2S5]O2S5!y\$_O2S5`O2S5aO2S5b!{%'a!{;$MQ5`!s8'_!s8$OQ5!#8a&5]!s8$RQ5\!{V$UQ5[!{V$SQ5T!{V7!#8S;4w!{X$VQ4XQ5JQ4VQ2VQ5>Q5?Q1bQ55Q5IO2S5c!s:$V!{X6@!{X+@!xY%d!{X4!sI&5d!{X6!sB,!{X3e!{X6!sp-!{X&f!{X?@O2S5g!t-'!{[$hO2S5!#ea'<!tN/!#Ra$5jO2S5k!{a<!sW-!{^$!s|$m!{^6!tK$n!sR'!{^$oO2S5!$+;-!uH$S5q!uK'!{a$rO2S5s!{<0@!#8,-?!{a&t!{a2@!{a$S5uQ!sA+!{aIB!{a3A!{a>S5v!tA0l!tf/!{d,S5!#F]&5xO2S5yO2S5zO2S5{O2S5|O2S5}O2S5~O2S60O2S61!{C&60!{C$fQ5~!{U'}!s8$kQ5|!s8'{!s8$mQ5z!s/$pQ5y!{p$sQ5x!{p$qQ5r!{p9!#8L<XQ2pQ5AQ5BQ5cQ5A!{r$WQ5X!{r$LQ5bO2S62!s:$t!{r6A!{r+A!xG$63!{r4!sI&63!{r6!sB,!{r264!{r6!sp-!{r%65!{r?!t'-!$7X1!s@-!#8I&66!{f<AO2S67!sW'iO2S68O2S69!{i6!t$-fO2S6:O2S6;!{f0!su$<!u?'cO2S6=O2S6>!{A0A!#8L$6?!z6+!{i$6!w'$A!sQ3fO3Q!sA%B!{lNC!{l3B!{l?6C!tA0lO3S6D!tl,!{o'S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6PO2S6Q!{x'PQ3hQ65Q6O!s8'N!s8$6Q6M!s8'L!s8$9Q6K!s/$;Q6J!s/$>Q6IQ3QQ6AQ6HQ3fQ6?Q6@!|%;!#8w;5B!|'$YQ5ZQ62Q5Y!|'$uQ5t!|'$eQ61O2S6RQ5uQ6@!|'6B!|'+B!xd%S!|'4!sI&6S!|'6!sB,!|'3T!|'6!sp-!|'&U!|'?!t'-!|'2!s@-!|'+V!|'<!sT-!#kN$6W!{}6BO2S6X!sO'!|$$YO2S6Z!|$0!u9-!{}$[O2S6\!{R0B!{}&]!zG+!{}%^O2S6_!sQ3fO3S6`Q!sD%a!|$ND!|$3C!#AQGB!#8k-A!{z/!wY&!uM$dO2S6eO2S6!v#$gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6m!{S'l!{A$UQ6k!s8'j!s8$VQ6i!s8'h!s8$WQ6g!s/$ZQ6f!s/$\Q6e!s/$_Q6d!|$$aQ6c!|$$`Q6^!|$=!#9/;5Z!|&$vQ5wQ6RQ5v!t,$4Q!}woh!}w'hQ6BQ6G!u/$CQ6Ff0!tz9!t|&8Q5wQ2VQ6DQ6EQ1b!tf%O2S6n!s:$bQ!}a5C!}a+C!zk%o!}a4!sI&6o!}a6!sB,!}a3p!}a6!sp-!y-&q!}a?!t'-!}a2!s@-!}a+r!}a<!sT-!}a&s!}a6!sL-!#bu$6t!}[0CO2S6u!u6'!{7$vO2S6w!}30C!#CE-B!}[&xO2S6y!sN3!}[$zQ!sD%{!}[NE!}[3D!#:]?|!tD0lO3S6}!to,!}a,~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;!{@&7:!zt$qQ79!s8'8!s8$rQ77!s8'6!s8$sQ75!s/$tQ74!s/$wQ73!s/$yQ72!s/${Q71!s/$|Q70!}m$}Q6~!}m?!$&a;!#^''!$1c+!s:t!#da'!$'h%2_Q!#c}&Q2pQ3uQ!$&W-3xQ!$%l'3}Q4}Q3~f!w7$<!u:-!#qC44aQ!#q#'4cQ!sT;!#pt,!#e4%!tM@2pQ!$;`13_!#d-%!}b%7=Q3~Q3^!tQ$5Q46Q4>!s/$pQ!#cL5Q!#cL&fQ4KQ4L!#t6DQ7=!#eU/49!tM%4=O2S7>Q4>!t&$}Q53!#eU,7>!#eU%4r!#eU$7?Q4xQ53Q7?Q2pQ4PQ2_Q5J!s/$VQ57Q58Q5c!s/$NQ3h!#@]$Q!#KU>Q!#KU&QQ5iQ5jQ3fQ5gQ5h!#eU9;!y-+!#eU05c!#eU,7@!#eU,4x!yD'YQ5JQ7@Q4YQ2p!#]s%5cQ5<!u3$PQ5QQ62!s/$!#;]$!#9oUQ!#9o&fQ67Q68!#^r;!wh55C!td$UQ5[!tU$U!td$nQ5oQ6RQ5nQ6!~]%TQ!#=U\Q!#=U&fQ6XQ6Y!#X1=!w/55[!to$sQ5x!t`$sQ2VQ6<Q6=Q6n!s/$[!t9$pQ!#4`eQ!#4`&fQ6uQ6v!#Q9?!vk6!xc$!#>$$6nQ6A!tz$]Q6!}<$!vb$O2S7A!s:$xQ!#=Q4D!#=Q'DfCO2S7B!#=Q3!sI&7B!#=Q5!sB,!#=Q17CQ!#=Q4!sp-!~m&DQ!#=Q=!t'-!#=Q1!s@-!#=Q&7EQ!#=Q:!sT-!#=Q$7FQ!#=Q4!sL-!#=Q$7G!sL-!u30!$,Y$7HQ!#<{-D!#H'$7I!#;m'1kO3S7JO2S7K!sQ3fO3Q!sA%LQ!#=KLF!#=K2E!#=K>7M!tA0lO3S7N!tl,!#=K'7OO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2S7[!{E'ZQ3hQ7DQ7Y!s8'X!s8$EQ7W!s8'V!s8$FQ7U!s/$GQ7T!s/$HQ7SQ3QQ7KQ7RQ3fQ7IQ7J!#Q&A!}p56H!{t$aQ6cQ7AQ6a!{t$zQ6x!{t$pQ7;O2S7\Q6zQ7J!{t6E!{t+EfDO2S7]!{t4!sI&7]!{t6!sB,!$=XC!sm-!{q&!$P`?!t$-!{q2!s@-!{q+_!{q<!sT-!{q&`!{q6!sL-!{q&a!{q0!u3-!{q&b!{F0E!#F>-D!{n&cO2S7d!sN3fO3S7eQ!sD%f!{qNG!{q3F!#PsGE!#Ps-D!{k/!$MM$7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2!{A'q!{/$^Q7p!s8'o!s8$_Q7n!s8'm!s8$`Q7l!s/$aQ7k!s/$bQ7j!s/$dQ7i!{n$fQ7h!{n$eQ7c!#PpC!#8f46c!{p$|Q70Q7\Q6|!t,$CQ!}eoh!}e'hQ7LQ7Q!u/$MQ7P!#PpC70Q2VQ7NQ7OQ1b!tf%O2!s7$gQ!}L5F!}L+FfEO2S7r!}L4!sI&7r!}L6!sB,!}LD!sm-!}L&!$}@?!t$-!}L2!s@-!}L+t!}L<!sT-!}L&u!}L6!sL-!}L&v!}L0!u3-!}L&!#Pd0F!}L/E!}L&xO2S7y!sN3fO3Q!sA%z!}INH!}I3G!#:<?{!tA0lO3S7|!tl,!}O,}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89!}R+89!zb$sQ88!s8'7!s8$tQ86!s8'5!s8$uQ84!s/$vQ83!s/$wQ8!sn$7yQ81!s/$zQ80!s/${Q7~!}[$|Q7}!#P^E!#:O3!#P^}3O6S8:!s3$!#OiI!sT;!#Oi+!$746f2!sD'i2<2H0!s2$<fYO5Q1F!%<,$e!uu&!t-%!$_O$!%o/%Q2UQ1Gfe!%nw-!%nr$!%nm&32ofjfifh!%?R+jO3S8;fgfffefdfcfbfaf`f_f^f0f\f[fZfYfXfWfVfUfTfSg02K4S8<Q1Efc!%A7$!%F8&8;O1f`f]Q2<Q2jQ1UO1S8!$'-5Q2!$>N%1IQ2<Q8=O2S8>!#442!sL+8>!#454!sC/!#46B!so0!#47$8?!#47=!t&0!$_b$8@!#4;'!sD0!#zS$8AO2S8B!#4?:!sX0!$_j9!sJ0!$U53!u80!$Aw3!tc$!#4:'Q8!$3G%8C!sM6fO3Q!s?+!#46G!s]$!#47/Q8!$A|$S8DO!#>^@!sb$l!th0!#47'8E!sc%!s$,S8FO2S8GO2S8HO2S8I!#3z+IQ3hQ8?Q8H!s8'GQ3QQ8BQ8F!sA$@Q8A!%wr$=@S8Jg02=`S8KO1Q1pQ8KO1g02>LQ11f1O2S8Lg02>jS8M!%fT%2B6S8Ng02?lS8O!s;'@WS8Pg02A6S8QQ8Qg02AVS8Rg02BZS8SQ!sQ&Q8PQ!sG$Q!sB$C>S8T!t[%F]S8U!s1%E3!w%$5O2S8Vg02CiS8W!vC$;O2O3S8Xg02DLS8YQ8XO4g02EVS8ZO7Q!t79Q!t2$Q!t,$Q8XQ!ss%1kO2S8[O3S8\Q8Y!sE'V!sE'y!t:%]O4Q8ZO7O7g02G@!t-,RO2S8^g02Gbf0f2g02HTQ1og02HnS8_O2!x:$og02INf0f2O2Q8_O3dg02J:!t0$`f1O3O4S8`i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#5%$@!zN&!#@8$0!vC$S8aQ8aO!#3A&8a!ud$!sF%1yO2S8!~<$pB112@f0!~/+O1S8ci2A7__arith!t=$AQ8Ae!#9M0!vH$JQ!yL/Q8LQ!y;,?HS8d!wR9!wi@!wA%`O2S8eg02F6S8fQ8V!wJ&S8gQ1CQ8QO1!snBeQ!y3&!x&%8Q8^Q8`!v}%!vq%!vh%!v`,2!$R>$`Q1If!z$%S8hO2!#8j,!vG/fPO2S8i!v>&!v+@Q!v#X]Q8fg02LFS8j!v8-~O2S8kQ13Q21O!yT$!v7&l!v7J!{Q%!sy%kQ1;O3S8m!vEN1zQ8bQ22O2S8n!yu'h!yu&}Q1~Q2aO2S8o!vY=LO2S8p!vY'_Q8>Q8oO2ef:O<Q!#;u/!%X-&!#;u+@Q!#;m8!$7D'!sI%O2S8!%G@3!sL+8!%GA5!sC/!#;mD!so-!#;m%r!#;m?!t&-!#;m%s!#;m,!sD-!#;m%tO2S8u!#;m<!sX-!#;m;!sJ-!#;m5!u8-!#;m5!$7-%!#;_4@!#;_X!$H#,!#;QE!$6l%!#;>6vO2S8wO2S8xO2S8y!#;>+yQ3hQ8rQ8x!s8'wQ3QQ8uQ8v!sA$sQ8t!}`CN!}`VX!#9352?!#93$z!|h&!#:7GzQ!#:+${!sw$!#9n+!}KF!xE$8a!#8O%?O2S8|O!#8L'|!}U%!#8B-Q8c!#8&&t!#8&O!#4|;!#7@Pz!#7@\!uT$}!#3e0Q!#71a!#6<J!wa%!#6-N!#5{+}!wL&!#5p1Q!#5a/q!#5a%6!#5a2!%dJ&!#5a+BQ2jQ1TO1S8~!#5i6!$46'Q2BQ8~O2S90!#5i4!sL&90!#5i6!sC,!#5iD!so-!#5i$91!#5i?!t&-!#5i$9!#Wm+!sD0!#5i$93O2S94!#5i<!sX-!#5i;!sJ-!#5i5!u8-!#5i5B!#JX/~!#JX$95!sM6fO3Q!s?+!#5wI!$Eq2Q8~!#b5F!s_$l!te0!%'M;96O2S97O2S98O2S9!#WN+99Q3hQ91Q9!#WN&97Q3QQ94Q96!sA$2Q9!~vD!#6:j1WO2O3S9:!#6:M9:!sc'LQ16O1S9!#JH$9<!#6Ja1WO2S9!$wl%1IQ9=Q9;!#6J;93!#6J~!#6J9!vG+!#6JT!uT%>!#6J~!#6J;!wa&!#6JW9>!wL&!#6J>90!#6J%2!#6J2!%sL&!#6J+E!#E,9!#qN'!sI%O2S9?!#6B4!sL&9?!#6B6!sC,!#6BD!so-!#6B%@!#6B?!t&-!#6B%A!#6B,!sD-!#6B%BO2S9C!#6B<!sX-!#6B;!sJ-!#6B5!u8-!#6B5E!#E,:E!#E,XE!#E,OE!#E,;9DO2S9EO2S9FO2S9G!#5q+GQ3hQ9@Q9F!s8'EQ3QQ9CQ9D!sA$AQ9BQ!#5q~!#5q,2D!#5+$H!#5qNH!#E,$9I!#E,b!vC$JO!#5a'J!#E,>9B!#5a~!#5a:H!#E,\!uT$K!#5a~!#5a<I!#5a]K!#E,E9?!#5a%1O<OMi2B3DJo!sE$Bi2C3C4!#j]$Ci2D3C3!|J%Df1f0O2n20!&3o&12!s/&!sF$:i2E3C2!%14$E!sS+1!sS;F3C1!#kx$F!sSEG3_!%LH%G!sSEH3_!#ln%H!sSEI2_!%Dw$I!sR?2122i2J3CC!#mY$Ji2K3CC!v8%K!v8EL3CC!u6%L!sS?2!sS$M4Cmsg!sT$Mi2N4Cinp!s4$Ni2O4Cs1!tE%Oi2P3Cn8!s3$Pi2Q4Hrn!s]%Qi2R3Ci!%{\$Ri2S3Cnx!s3$Si2T4Cput!s4$Ti2U2SF!s2$Ui2V4Hstk!s4$Vi2W2DJ!s2$Wi2X4Hinv!s4$Xi2Y2HG!s2$Yi2Z2HA!s2$Zi2[2HM!s2$[i2\1C!s1$\i2]1!t0%]i2^2M'!s2$^i2_1!sS%_i2`3I0!s>%`i2a2I!vV%ai2b2i!s>%bi2c2w!s2%ci2d1b!s1$do").
Qed.

  (** an ib_sfields fact survives a change that misses the state block and the window *)
  Lemma sf_agree : forall (s : inflate_state) (M M' : word -> option byte) (F : franges),
    ibctx v -> ib_sfields s M -> agree_out F M M' ->
    (forall a n, (S <= a /\ a + n <= S + 7176) \/ (W <= a /\ a + n <= W + WN) -> disj_franges F a n) ->
    ib_sfields s M'.
  Proof.
    intros s M M' F C SF HA DJ.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    unfold ib_sfields.
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Smode]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Slast]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Sws]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Swh]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Swp]|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; right; lia | lia | lia | lia | exact Swin]|].
    split.
    { intros Hm. destruct (Stabs Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DJ; left; lia | lia | lia | lia | exact (T5 o Ho)]. }
    destruct Sarrs as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    unfold ibarrs. split; [exact L1|]. split; [exact L2|]. split; [exact L3|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; left; lia | lia | lia | lia | exact Cl]|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; left; lia | lia | lia | lia | exact Cw]|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; left; lia | lia | lia | lia | exact Cc]|].
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Cn]|].
    eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Cs].
  Qed.

  (** the form with the model's state unchanged: the change also misses the state block and the window *)
  Lemma ibmem_gen2 : forall (b : ibst) (w' : iw) (i' : ZArmsGen.ib_inst) (I0 I0' : Z) (M M' : word -> option byte)
                            (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_g a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    w_s w' = w_s (b_w b) -> ir_put (w_r w') = ir_put (w_r (b_w b)) ->
    cell s6a_segs M' (NF + 32) 8 (I0' + ir_next (w_r w')) ->
    cells s6a_segs M' (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    (0 <= ir_have (w_r w')
     /\ (ir_have (w_r w') = 0
         \/ (NIN <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= NIN + NN)
         \/ (INP <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= INP + INN))) ->
    cell s6a_segs M' (CP + 8) 4 (zlength (snd i')) -> cell s6a_segs M' (CP + 12) 4 (if fst i' then 1 else 0) ->
    (fst i' = false -> zlength (snd i') = INN /\ cells s6a_segs M' INP 1 1 INN (arr_get (arr_of_list (snd i')))) ->
    IBMEM v (mkB w' i' (b_o b)) I0' M'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbMem6a ()) [] "#'V;p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g001Ig002dS10g005KS11Q11g005iS12g006LS13g006jS14Q!s%1g007OS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0084Q12Q13Q17!sY%=O1S1>pB1000S1?Q1?g008Vg009ap,1vO1g00;=S1@p,1vf8f5f3O4g00<Yf2f4f3O3Q!t$$=fS1Ag00>?S1BQ1>f6f0!sc$>YS1CQ!t7%DO3O1Q1AQ!sI'1O1Q!s<%!tQ%i201xpB1120g00?;g00@DS1Ef5O2Q!v7&34VS1Ff1f0O2g00CEf8f2f1O3!si'11n!si$1i221a!s1$2g00DUQ1Ef7g00El!uQ+GGO4Q1Bg036:S1Gg00JJS1Hf=O1Q1Hg01b\S1IQ!wb$46S1Jf>O3O1O3!u9$1g00SWS1Kg00U4S1Lf>O!uI$KQ1LQ!s^$Q1Jf?!sY$1O3g00KdS1MQ1Ef:g00LlS1Ng00VN!t_+P=S1OQ!x&%PO2S1Qg00Q@S1RQ!s%7g00Q_S1S!x<%T!s,%U!t<$!s1$VQ1Nf<g00WhS1WQ1Lf?!sA$2O5g00YFS1XQ1Ef;Q1Nf=Q!sH%@!sH%Q1OQ15O1!t7$S!tk$ZOS1Y!sI+!uv%[mS1Z!s1%]Eg00^dfA!sD%N!sv&!s5$S1[f0O2O3i231jpB0123O7g00`>S1\g00`YS1]g00a5S1^Q!t5%!s`&_!xW$aSS1`!w=%Q1_Q1^O3Q1`Q1\Q!s^%mS1!zq&Q1Nf>Q1[O2S1bO2Q1]!t[$bQ1_O2S1c!s4$!{E,cH!s1%O2S1dO2O2!sz+dbS1e!sz'!sp'!se%e!se+f=S1f!sh,gO2!s$'Q!xX%=Q!xS$gXS1h!ss'O!}8$S1iO2S1jQ1Ug00i2S1k!vh%jJS1lg00jgS1mg00kGS1nQ11O1fAO3O2O5!t&&>!t[$!s}/!~u&P[S1o!x-$!vb%p!xA%UQ1m!t1%kgS1q!s4$!t#&BO3!xa,^n010!s#$20000O5!w?$mQ!sY1C!{9$lDO3!vQ$!wa%k!s+$l!sN/DO3S1rO2Q!vG+3Q!z7%@!vh+!z,3!sR+Q!yu'ldQ1r!zz$7O2!~K%g01:!us$f>!w}$g0188S1sQ1^g00nZS1t!w`,u!ts$s!vP$t!vP2!s%'oQ!vT+S!s^$!s/$wO1S1xO1S1yO2S1zg018TS1{!se'!sV&|!s6$o!s%'!se$S1}O1S1~O1S20O2S21O2S22!#3E&191S23!t^-iO2S24!{D$S25O2S26!zO&uQ26Q!#7-$g019QS27!#3f%GfFg01eFS28!s8&HO3O5fDfBO4f0!sa'\Q22Q25!sj&Q!se+KfJQ!s`+L!s`$HfF!s`$!sW$g015B!w'$G!|&'!vb$N!v\4!s%;!v-%4!v:-4Q1pO1S29!#4Y&!s$AS2:g016\S2;O2Q1P!~o$NcS2<!xM+2=!xM&!s:'Q!w1%>!zY,23!sC,1OQ18O1S2?O2S2@!w7&AQ1]!sJ-{Q!xB3o!x^-2B!tk'CO1S2DO2S2EO2S2FO2S2GO2S2H!vO%2=Q2H!w>4PfO!w>,Q!w>$MfK!w>%!sW%\Q2>Q2G!s`4TfS!s`,U!s`$QfO!s`%!sW%\Q2AQ2F!s`4XfW!s`,Y!s`$UfS!s`%AQ2Fg01Hl!ux+O1!v[$!#5d$1JMS2IQ2I!w$-;O2S2J!vA$}O1S2K!w_$M!sI,O1S2L!#67$2LQ2JO2O2S2M!wW-L!x=$S2N!wI&O!vQ&MQ2O!u54]f\!u5,^!u5$ZfX!u5%MQ2Og037`faf`f_f^f]f\f[fZfYfXfWfVfU!#?%&2oo!#>~$fWf2f1Q1`!s%'!{C$2Lf2!#9,&f2f!y]$PQ1N!t{$O!{>1!s/$2BO1S2Q!zp1RO2S2S!#9F+!sg7!sj$!s_3TO2S2U!tQ'!tH82C!sU,VO2S2W!#9h&!t8=29O1S2X!s_,YO2S2Z!t6-!|\,!sr%`g023OS2[!v9,!#6:2wO1S2\O2S2]!u#1!sL0:O1S2^O2S2_!t$&Q!s{&!s~+!#:a%!sk/j!uH1!#;+'!}i%`!t>2!#;J,2XO1S2aO2S2b!uB+Q!u=0e!t=5g!sO'!sI&a!sI5d!sI2^!v[/:!sC/BQ11f2g023lS2c!#D]&f1Q1iO3S2d!sP65CS2eO3Q!sC&g00n@S2f!zr%Q!s/+1\g026Zg027!s6%1O2g027Q!s3%!{>$4g0281O3S2g!t2$sQ1^f0O2S2h!tB,4g029YS2if1!#FO+f3g02;2S2jg02;R!|4%O1S2kO3!vi%i243lenpB0124O2i251P!s3$5!ws&!uG%Q2iQ1QO1S2l!ut/!#=z$!sr'!s$5!}>33O2S2m!xp%f3f2O2S2nQ2WO2S2o!y4+2Zf3!wO&n!{+0S2p!xk6!zY&!sZ-1z!xH0g01=[S2q!sN5NQ!s<'!~h91x!~&/!#:7$r!tX%s!{W9!t'-!{W/2`!uI/!{,&S2t!tr-0R>S2u!tr8!s<&g01Ag!v+'S2v!sj%w!{n6!se-!{n;!sI-!{n5!tz-!{n53Q!{i-2!{i&x!sK5!{d$!s>&!{_7Q!{5%!{'/5Q!z~24Q!zi,!zb'!z]53Q!zU-2!zU;S2y!s51zf0!x3,!zU%2nQ!#83/2U!v&$2o!s:$2p!}S$<fS2{!{>04!vN%1Nf4!{J%|!{;$!sm,Z!sI'2|!#7>1S2}!{8<!sZ,!{8%S2~!tE-q!sL4!zZ&30!zZ9!su-!zZ2!si-!zZ'31!t9-u!t95!z<%32!z<6!t6-!z<;!sI-!z<5!t4-!z<54!z</3!z<%33!sK5eO3Q!s>'!z<J6!z<35!z<H4!z</3!z<<34O2S35O2S36O2S37O2S38O2S39g039GS3:Q1|Q20O2!#81$Q1|O2S3;!v4%!s?/21!#MH&!s+%!sH&!sV%<g039oS3=g03:KS3>!s|%!#YI$0000i262Ha!u>$6Q3<Q3=!t0'!s}/126g03:oS3?!#L>0!t;'!#NI'!s7'!sB,!vF%!tn-!uQ&DO2Q!uF,D!uF,E!sV3!td$!u1&D!u1,!u'7E!u'1Q3?!#FP,?!tb,<!t~2!sB/@!tN3?!#FH&!sH'L!u^,!s<-N!wN31!s%+g02=@S3@g02=`S3AO1Q1nQ3AO1g02WkS3BQ11Q!s+$g02>LS3C!yc$O2f2g02SdS3DQ11O1O4f1Q!sC%3O2S3EO4g02>jS3F!sF$g02?HS3Gg02?lS3H!s;'@WS3Ig02A6S3JQ3Jg02AVS3Kg02^?S3LQ!sQ&Q3IQ!sG$Q3KQ!s=9g02B6S3M!sB;ZS3N!sB:C>S3O!uZ%E3S3P!v;$!{k$Qg02DLS3RQ!s<&!#NH%2S3S!uY$EVS3TO7S3UQ!t,9Q!t$'F]S3V!vm$S!ss'!#UM%2O3S3WQ3RQ!sG&Qg02CiS3X!~m$R!sG%YO4Q3TO7O7Q!u[9!tO@!t%+Q!s|&TO2O3!tB$S!t#&!sfB!to0!sl'V!tj%Z!si&S3[!tolY!toY!vx%6O2S3\!vP+S3]O7Q1CQ3JO1!yV:!u'<UQ3[O7Q3]O7O8g02G@!sN,KO2S3^g02Gbf0!{z$HTQ1mg02HnS3_O!#Yk$mg02INf0f2O2Q3_O3dg02J:!tx$^f1O3O4S3`i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#8H$;i2<4__x3!s4$<i2=4__x4!s4$=Q!~^-!#<q-f0f!#3~&Nf1f2O2S3aQ1Nf0!zA$S3b!#<},!s=%TO2!sZ'!sQ+VO2S3c!#9E$!sS0Y!sS/f!#9o%!tL,!t@&d!sW&2!#3N$e!t[$!y~%!sw0!y7%!#Lz&3ef4!#;H&!#6d':!s+$;!s+$<!s+$=f0!#6a'f;f<Q2Lf8O5i2>7__arith!vy$>i2?7__sat13!s7$?i2@!s7&4!s7$@i2A!s7&5!s7$Ai2B!s7&6!s7$Bi2C!s7&7!s7$Ci2D!s7&8!s7$Di2E!s7&9!s7$EO3i2F1H!wm$Ff0O1!#BR22]!#Fs-!#R61!#Hv$2[Q!#Dp-!sh6!#@G,!sh23!t?'34!sf/!sc,L!#oz$!wG$5f4O2S3f!#Dr3!sI&3f!#U24!#Do8!sW,!#M%1!#Dl+!sz-r!te4!#Di'!so-!#Di1!sf-!#Di'g!t6-u!t65v!tY1!#Df'!t3-!#Df:!sI-!#Df4!t1-!#Df45!#Df-4!#Df%h!sK5eO3Q!s>'!#DfI7!#Df26!#DfG5!#Df-4!#Df<i!s5/f0Q2[g02i0S3j!un%!#pl%gO1O1S3kO2S3l!uL$!#?H$k!#pj0Q!#pe-d!#r2%g!#R;%3m!va%1NQ3mQ!sr%!#P/+!wt0Q!sR'3!#Ps&O!{;66!sv'f6f5O2S3o!{;4!sI&3o!{;K!sW,!{;<!sz-!{;>!so-!{;2!sf-!{;+p!{;6!sN-!{;;!t3-!{;;!sI-!{;5!t1-!{;56!{;/5!{;&q!sK5!{;$!s>&!{;J8!{;37!{;H6!{;/5!{;=r!s5/Q!zo/!{4%h!{4%s!z{>e!z{&h!z{'tO!z{+tQ3sO2S3u!z{;!sR&3u!z{/!|`%!#j41!#o|5!#mP$6!#[b11S3vO2S3wQ2KO2Q2LO2S3x!sx$LQ3wO2S3y!|-38!u%'f8f7O2S3z!|-4!sI&3z!#V723{!|1<!sZ,!#V7%3|!|46!t$-!|4>!sr-!|42!sf-!|4+}!|46!sN-!|4;!t3-!|4;!sI-!|45!t1-!|458!|4/7!|4&~!sK5!|4$!s>&!|4J:!|439!|4H8!|4/7!|4<40!s/'1O2S4!s0$3O2Q3xQ3yg02iMS44!|E0k!zF$45!#q4$46!|H9h!|H&k!|H&47O!|H'47Q45O2S48!|H:!sR'48!|H+S49!{>3:!sw'f:f9O2S4:!{>4!sI&4:!#8FJ!sW,!#8F;!sz-!{8>!so-!{82!sf-!{8'4;!{86!sN-!{8;!t3-!{8;!sI-!{85!t1-!{85:!{8/9!{8%4<!sK5eO3Q!s>'!{8J<!{83;!{8H:!{8/9!{8==!s51>Q46g02TBS4?!yZ3;O!yZ';f:O2S4@!yZ4!sI&4@!yZK!sW,!yZ<!sz-!yZ>!so-!yZ2!sf-!yZ+A!yZ6!sN-!yZ;!t3-!yZ;!sI-!yZ5!t1-!yZ5;!yZ/:!yZ&B!sK5!yZ$!s>&!yZJ=!yZ3<!yZH;!yZ/:!yZ=C!s51Df5O2i2G2H!#T5$GQ49Q44!vH2Q1Nfi!#5N%l!#5N&E!v?%1NQ4E!#6@%!sB$S4FO2S4G!vs&S4H!wa2Q!sa'4G!wb&S4IQ4DQ4H!#?+%!tF/j!tF&m!tF'JO2S4K!tI'J!tI&!sE$S4LO2S4M!tI$S4N!{|3<!u%'f<f;O2S4O!{|4!sI&4O!{|K!sW,!{|<!sz-!{|>!so-!{|2!sf-!#}[,!{y2!sK-!{y;!t0-!{y;!sI-!{y5!t1-!{y5<!{y/;!{y&P!sK5!{y$!s>&!{yJ>!{y3=!{yH<!{y/;!{y=Q!s51RQ!yt+1Nfk!z=&n!z='S!z/&!s7$S4TO2S4U!z/&VQ!#704>O!z2'>f=O2S4W!z24!sI&4W!z2K!sW,!z2<!sz-!z2>!so-!z22!sf-!z2=!sK-!z2;!t0-!z2;!sI-!z25!t1-!z25>!z2/=!z2&X!sK5!z2$!s>&!z2J@!z23?!z2H>!z2/=!$'kDO2S4Yf8O2S4Zi2H2H5!sz$!#_S$Gf0O5i2I2H!#d|$IQ4I!#5x&!#6J'JO2S4[!vB$M!w&$S4\Q4RQ!s:&U!s:&]Q4Z!t%3!s{%f0O6!s:&2O6i2J2H!#ew$Ji2K2H!u[%Kf:!sV'i2L2H!#sT$LfU!s<&!#aN'!y8&]!#\?-!#`^2g!s2&!#Z<+!s`0!#Td,!s`3p!s`'r!s^-!|{-!#HZ'f7f6O2S4^!|{4!#HQ&^!|{K!sW,!|{<!sz-!|{>!so-!|{2!sf-!#A,'_Q!|~5!sN-!|~;!t3-!|~;!sI-!|~5!t1-!|~57!|~/6!|~&`!sK5!|~$!s>&!|~J9!|~38!|~H7!|~/6!#82<a!s5/f0!vw']!uf/!z'$g0235S4bQ3{Q43Q4bQ2[Q42Q2{Q3|Q41!u:'1Q3@Q!#z8-!#z,$!#yc%!tB$cf1Q3EO4Q!#yc%Q3G!#r?O!#tDN\!#v5g^O2O3!#wv+!#tG'!#t0<!t2T1yO2O3S4d!t5+O8Q3^Q3`!#sf$!#sZ$!#sQ$!x]$:!s+$;!s+$<!wD,!zo&Nf0!us$!#rN3^!xY%Q1\Q!#qs$!#qj&1!#nE%!#qH:f0f8f9!~],1O!#pj$>O3O3O3!#5D0!#37$!}b%2[Q!y}'!sA,3!$3g&!#W5$Q!#4^19O!#4^&9!#8S$e!#4^3!sI&4e!#4^J!sW,!#4^;!sz-!#4^=!so-!#4^1!sf-!#4^'fQ!#4^4!sN-!#4^:!t3-!#4^:!sI-!#4^4!t1-!#4^49!#4^-8!#4^%g!sK5eO3Q!s>'!#4^I;!#4^2:!#4^G9!#4^-8!#4^<hO!#4^02[!#>7&^!#\R%iQ1`Q46Q49O2Q4>Q!s7%!t#$Q4F!#fy'4HQ4I!v7$3j!#^:$Q4R!s/'!#^>0o!#FP$j!#^>%k!wQ5Q1Nfl!#G7%o!#G7&l!wH%1NQ4lQ4jO2S4m!#^>:!sR&4m!#^>,nQ4YQ4k!#Ga5!$3'&Nf?f>O2S4!#og4!sI&4!#ogK!sW,!|+<!sz-!|+>!so-!|+2!sf-!#Ga<!sK-!|%;!t0-!|%;!sI-!|%5!t1-!|%5?!|%/>!|%&p!sK5!|%$!$Ip&!|%IA!|%3@!|%H?!|%/>!#GaHqf5!sq&GQ4n!#W_8m!zo&p!zo'rO!zo+r!{a&!sB$S4sO2S4t!#W_'u!wX2Q!sa'4t!#W_'vQ4qQ4u!#W_5n!tF&q!tF'wO2S4x!tI'w!tI&!sE+y!tF$!{j3@!t{'f@f?O2S4!#oK4!sI&4z!{jK!sW,!{j<!sz-!{j>!so-!{j$S4{!so'`!si/!{m$S4|O!{p7!sN-!{p;!t6-!{p;!sI-!{p5!t1-!{p5@!{p/?!{p&}!sK5!{p$!s>&!{pJB!{p3A!{pH@!{p/?!{pI~Q!yq+1Nfo!z:&r!ys%!z%&!s4&S50!z%%!#6p4BO!z+'BfAO2S51!z+4!sI&51!z+K!sW,!z+<!sz-!z+>!so-jO2S5!te-`!si/bO2S53!t92u!t95!z+;!t6-!~C%54!z/6!sL-!z/5!t4-!z/5B!z//A!z/%55!sK5eO3Q!s>'!z/JD!z/3C!z/HB!z//A!z/9S56O!z2157f8O2S58!sw$!#VV3Q4v!#WS3wO2S59Q1]Q4y!v|$Q4~Q!s7%50!s7%!su;!#WM0!s0$J!s+$Kf>!sJ'!s+$LfY!#W;2!#Es$2[Q!#B6$!s9$;!s9'=O2Q4Df0Q4A!#BB,LO2S5:!wY$BQ11Q4L!$&+-4KQ4N!v`%4[Q4\!v0%Q4RQ!sZ0T!$&`:4SO2Q4VO!#AX4!s?$]!sv&!#C9+Y!#C9+4{Q4|Q4~Q4{!t~'!|0'!}i$!$OJ$NfAf@O2S5<!|<&=Q!~J2A!zb&<!~A4!s@-!~AI!sW,!~A<!sz-!~A25;Q5=!tM,`!u<%>!sT'!~+$?O!~+9!s|-!~+;!tj-!#92:!sI-!~%5!t1-!~%5A!~%/@!~%&@!sK5!~%$!s>&!~%JC!~%3B!~%HA!~%/@!#92G5A!wJ$2!#J-2tO1O1S5B!#J-$5C!{-61Nfq!#9a%t!#9S&D!vO%1NQ5DQ5BO2S5E!#B1&5F!we2Q!sU'5E!#6l'GO2S5H!zm3C!s}'fCf!s{$I!zv4!sI&5I!zvK!sW,!zv<!sz-!#:9=!so-!#J'1!sf-!#J'<!sK-!{,;CO2S5J!t3'gO2S5KO!{37!tY-!{35!t7-!{35C!{3/B!{3&L!sK5!{3$!s>&!{3JE!{33D!{3HC!{3/B!{3IMQ5CQ4b!yR0!zQ+fD!vg%N!yR4!zE'N!$8825O!yU<!sZ,!$88%5P!yX6!t$-!yX$S5Q!y[9DO2S5R!sx'jO2S5SO2S5T!yd,!sI$U!su'bO2S5VO2S5WO2S5X!yp6!tK-!yp;!u<-!ym$Y!ym8!sL-!~%&Z!yp0!t7-!yp5D!yp/C!yp&[!sK5!yp$[!ypPF!yp3E!ypHD!yp/C!yp7S5!#=l%S5]O2S5^O2S5_O2S5`O2S5a!#gA%5`Q4bQ5PQ5_!s/$QQ5^Q2{Q5XQ5]!s/$TQ5Wg02JYS5bQ5RQ5Sf2f1O4!#b-$!#b4,GQ5H!#Qy8r!#6b%u!#6b&cO2S5!$VR%Q5c!#7W%!sE+!#^h$S5fO2S5g!x_2Q!sd%h!wu$!#_]$S5iO2S5jQ1`Q5OQ5aO2S5kQ5g!#R55s!tZ&v!t;'lO2S5!$yN%Q5l!tZ&!sE$S5nO2S5!#WD$S5p!{^02Lf!$+q'fE!{A%q!}N4!sI&5q!#7zJ!sW,!#7z;!sz-!#7z=!so-!#7z1!sf-!#7z<!sK-!}0;!t0-!#@%:EO2S5r!sL'!vd$s!sO0^!t7/!}0$S5t!|f0E!}3/D!}3&uO2!sK3!}3$!s>&!}3JG!}33F!}3HE!}3/D!}35S5vO2!s$3S5wQ!y}+1Nft!zF&w!zF'x!z8&!s7+!#YG$S5z!#8]2GO!z5'GfFO2S5{!z54!sI&5{!#8]3|!z8<!sZ,!#8]&}!z;6!t$-!#8]%~!z>9GO2S60!sx'jO2S61O2S6!zG-!sI$3!su'bO2S64O2S65O2S66!zS6!tK-!w%$S67!zV6!u?-!#Bq$68!zY6!tK$9!sO'dO2S6:O2S6;!z\0!t@-!sD$!$A_2G!z\$S6=!yX+!z_$6>!sN5eO3Q6>O2S6?!zbNI!zb3H!zbHG!zb/F!zb1S6@!x|&6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6!vA$H!#8x%6GQ4bQ5}Q6F!s/$~Q6EQ2{Q66Q6D!s/$2Q65Q5bQ60Q61f5f4!#8s0S6Ii2M2H!#R[$M!#9&$!#Sv,5j!#Sv25lO2S6!#Dd$!#gl$S6KQ5wQ!s:&!#T2$S6LQ6I!s{9!#S|,5!s0&!$fG+!sJ%GQ4|Q3jQ5>Q5?Q5A!s/$3Q44Q5CQ5HQ!#Bp'5OQ!#;}I4b!#;}$Q5bQ5UQ5V!#;xA5gQ5jQ!#:P'5mQ5pQ!#36$!~\%5|Q!wNJ4b!wN-3Q64!wN7M!wH@6JQ!w++6LQ!sT;!vyGf4!#X91@!#X91[!#X922[Q4C!#7k%[Q4!#EA02Lf=!#5R'=f<O2S6!#G14!sI&6N!#<aJ!sW,!#<a;!sz-!#<a=!so-!#<a1!sf-!#<a<!sK-!#<a:!t0-!#<a:!sI-!#MW4!t1-!#Fe4=!#<X-<!#4w%O!sK5eO3Q!s>'!#4tI?!#4t2>!#4tG=!#4t-<!#ye;6P!s5/!#ye2jO2S6!y_$4kQ4nO2S6RQ4YQ!s:%!t&$Q4!$ac+4uQ4!#9S%S!#]X,~!#yk8sO1O1S6!#^h$S6U!wW5Q1Nfp!#>'%s!#=r%6V!wN%1NQ6VQ6TO2S6!$>=+!xa0Q!sR'6!$?%&O2S6XQ57Q6UQ4?Q5M!#sK,6XQ44Q5FQ5GQ5MQ5FQ3jQ5dQ5fQ5k!s/$p!#jU5F!t\'fFfEO2S6Y!|c4!sI&6Y!#?726ZQ!|f;!sZ,!#?7%6!sL-!|i+!t$-!#?7$6\Q!|l8!su-!|l2!si-!$'V&6]Q!|o5!sN-!xP&^Q!|r5FO2S6_!t9'gO2S6`O2S6a!xJ5!tb/dO2S6bO!|~1!sr$c!tC':O2S6!%I#2F!}+/E!}+&eO2S6f!sN3!}/$eO!}/OH!}/3G!}/HF!}//E!}/3S6!zG+hO2S6iO2S6!|u$kO2S6lO2S6mO2S6!|{$of8O2S6p!#8q,!#9k/G!zb$hQ5i!zb$hQ6KQ!sT;!#jd=B!#9Q1]!#9Q/6PQ3jQ6QQ!~Z+!~<;54Q56Q57Q54!tg$JQ5K!|Z$JQ5Y!~],5n!~Q&q!wl&5mQ5pO2S6rQ1\!#<3$O2S6sO2S6tQ5wQ6qQ4bQ6ZQ6n!#=a&m!s8$[Q6l!s/$\Q6k!s/$]Q6j!s/$^Q6iQ2{Q6aQ6hQ5bQ6_Q6`!#?54!#?7'6t!#T155xO2S6uQ5zO2S6v!{W2!sE&wQ6LO2S6xQ6oQ6v!#SA5u!#4t%x!#4t&yO2S6zQ!#4w%y!#5i%!sE+!#G}&|Q1`!#@Q$O2S6}Q!sY+1Nfv!sz&y!s['~!sl&!s7'7!#x;$S71Q!#Lu1I!#4d'IfHO2S72!#4d3!sI&72!#4d273!#4d;!sZ,!#4d%74!#4d5!t$-!#4d$75!#4d8!su-!#4d1!si-!#4d&7!#Lc6!sN-!#4d$7!#Lc6IO2S78!t9'gO2S79O2S7:!#4d5!tb-!#^K$7!#Lc0!sr$<!tC':O2S7=O2S7>!#4?/I!#Li$7?!#3q'1iO3S7@O2S7A!sQ3eO3Q!sA%B!#4mMK!#4m2J!#4m=S7C!tA0lO3S7D!tl,!#4s&S7EO2S7FO2S7GO2S7!yT$!uk$JO2S7KO2S7LO2S7MO2S7NO2S7OO2S7PO2S7Q!}s&7PQ4bQ74Q7O!s/$5Q7N!s/$6Q7M!s/$7Q7LQ2{Q7:Q7KQ5bQ78Q79!#H_4O3S7R!u;$!#Ha46x!#M'2!}+$7SQ1]Q6!#R@$S7TQ6}Q!s:%7!#y~$S7UQ!s{;!#M'G56!#Lq34Q5ZQ5\Q5kQ5ZQ3jQ5rQ5sQ5wQ5rQ6bQ!#KoF4b!#Ko,7Q6C!s/$8Q6BQ2{Q6;Q6AQ5bQ69Q6:!%\o$!vH1!#5?%!#9=5\!to$tQ5v!t`$tQ3jQ6cQ6dQ6o!s/$<!#3G2H!#3G'Hf!xv$V!#3G3!sI&7V!#3G3W!#3G;!sZ,!#3G&X!#3G5!t$-!#3G%Y!#3G8!su-!#3G1!si-!#3G'Z!#3G5!sN-!#3G%[!#3G5!t6-!#Y+$7\!#3A5!sL-!#3A%]!#3A/!|Y$^!t=':O2S7_O2S7`!~n0H!#A&-G!#3>%aO2!sK3eO3S7bQ!sA'!#3;IJ!#3;2I!#3;?c!tA0l!tf/!#A,+S7d!w%'eO2S7fO2S7!|v$hO2S7iO2S7jO2S7kO2S7lO2S7m!#3/&l!~l$XQ7k!s/$YQ7j!s/$ZQ7i!s/$[Q7h!s/$\Q7g!s/$]Q7fQ2{Q7`Q7eQ5bQ7^Q7_!{w9!{y0I!}y/vQ44Q6fQ6g!{j$f!{y$=Q6>Q6}Q6=Q7a!t;$3Q!#5'R4b!#5'%4bQ7;Q7J!s/$>Q7I!u'$AQ7H!u'$?Q7@!u';!~$<6g!u,$?Q6@!tv$?Q3jQ!xt$Q1`Q7WQ7mO2S7n!s:$@Q!~32J!~3+J!#:f$!$G[4!sI&7!$G[2S7p!~3<!sZ,!~3'q!~36!t$-!~3&r!~39!su-!~32!si-!~3+s!~36!sN-!~3&t!~36!t6-!~3&u!~36JO2S7v!sO'dO2S7wO2S7x!~90!t@-!~6$yO2S7z!}i0J!#>Q%{!}/+!~9%|O2S7}!sQ3!~<$~Q!sD$80!~?NL!~?3K!#LCGJ!~</I!#>N,8!xo$S8!s'$3O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<!|F&8;!{h$qQ8:!s/$rQ89!s/$sQ88!s/$tQ87!s/$uQ86!s/$xQ85!s/$zQ84!s/$}Q83Q2{Q80Q82!|O$~Q7|!|O=!~X<6@Q44Q7cQ7dQ7nQ7cQ!~Ft4b!~F&4bQ7BQ7G!~X$CQ7Ff0!tz9!t|&IQ7d!~0$DQ7E!~0$3Q7QO2S8=Q7DQ8!#I^3K!~0+K!zh$8>!~04!sI&8>!~038?!~0<!sZ,!~0&8@!~06!t$-!~0%8A!~09!su-!~02!si-!~0'8B!~06!sN-!~0%8C!~06!t6-!~0%8D!~06!sL-!#==$8E!~&0KO2S8F!t='!{6$GO2S8H!}Z0K!#==-J!~&%8IO2S8J!sN3eO3S8KQ!sD%L!~&NM!~&3L!#=C>8M!tD0lO3S8N!to,!~0,OO2S8PO2S8!yq$RO2S8SO2S8TO2S8UO2S8VO2S8WO2S8XO2S8YO2S8ZO2S8[!|3&8ZQ4bQ8@Q8Y!s/$AQ8X!s/$BQ8W!s/$CQ8V!s/$DQ8U!s/$EQ8T!s/$HQ8S!s/$JQ8R!s/$LQ8!}5$8MQ8PQ5bQ8NQ8O!~<?!#;i:!#I7,!s0'!s:91!s0&F!#n#&!#I6@4Q1\Q6zQ6|O2S8\Q1\Q7SQ7!vQ$]Q6}Q8\!#Um26~O2S8^Q71Q7nQ8^!sC$NQ1Nfw!#U0%z!$NB/!s4&S8_!zX$Q4bQ7pQ!#6F[2{!#6F%5bQ7vQ7wf4f3!vm5S8`!u~$!#Ly$!#LU+IQ8]!#Mv3!uH$aQ7U!uH$a!|3$_!||$Q!sm;f3!#M^/!#K^46rQ6!w0$6rQ3jQ6uQ5zQ6oQ6uQ6|Q44!#Co%7nQ7`Q3jQ7<Q7=Q8=!s/$y!yL$?Q!zWe2{!zW&5bQ8FQ8G!#E$?M!yp+!#9N&7e!tz$AQ7H!tk$A!tz${Q7|Q1`!x7%O2S8bQ7{Q8IQ!#7o1!%o-&NfL!#4/$c!#7o3!sI&8c!#7o3d!#7o;!sZ,!#7o&e!#7o5!t$-!#7o%f!#7o8!su-!#7o1!si-!#7o'!%\]6!sN-!#7o%h!#7o5!t6-!#7o%i!#7o5!sL-!#7o%j!#7o/!t:-!$/d$8k!#7A/L!#Bp$8l!#63'!#7l$mO2S8n!sQ3eO3Q!sA%o!#7iMN!#7i2M!#7i?p!tA0lO3S8q!tl,!#7i+rO2S8sO2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{O2S8|O2S8}O2S8~!|8'}!{c$eQ8|!s/$fQ8{!s/$gQ8z!s/$hQ8!|n%iQ8x!s/$jQ8w!s/$kQ8v!|A$nQ8u!|A$lQ8m!#L>A!#Za47HQ44!#CZ%8bQ80Q3jQ8KQ8IQ1`!~6%O2S90!s:$m!|C3M!|C+MfLO2S9!$]%4!sI&9!$]%K!sW,!|@&9!#{:6!s}-!|@%93!|@9!su-!|@2!si-!|@'94!|@6!sN-!|@%95!|@6!t6-!|@%9!%Pr5!sL/!|@%9!#d]-^!t:/!|@%98!{m0M!#A'-L!|=%99O2S9:!sN3eO3S9;Q!sD%<!|@NO!|@3N!#L/GM!#L/-L!|:-9=!u@%>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9G!#<m$2[Q9GQ4bQ92Q9F!s/$3Q9E!s/$4Q9D!s/$5Q9C!s/$6Q9B!s/$7Q9A!s/$8Q9@!s/$:Q9?Q2{Q9<Q9>Q5bQ!v9$!#L+C!#9\482!|?$MQ8PQ90Q8M!}D$dQ!~4n4b!~4&4bQ8oQ8t!~F$pQ8s!#L+C8P!}v$qQ8r!}v$dQ8~O2Q8qQ9=Q!}s2N!}s+NfMO2S9H!}s4!sI&9H!}sK!sW,!}s'I!}s6!s}-!}s&J!}s9!su-!}s2!si-!}s+K!}s6!sN-!}s&L!}s6!t6-!}s&M!}s6!sL-!}s&N!}s0!t:-!}s&O!}K0N!}s/M!}s&PO2S9Q!sN3eO3Q!sA%R!}pNP!}p3O!#;2>9S!tA0lO3S9T!tl,!}v,UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`!}y,`!}:$IQ9_!s/$JQ9^!s/$KQ9]!s/$LQ9\!s/$MQ9[!s/$NQ9Z!s/$OQ9Y!s/$QQ9X!s/$RQ9W!s/$SQ9V!~&$TQ9U!#KrE!#n'>!#Kr63O6S9!&7w$!#nB46sQ3jQ6wQ6LQ6oQ6wQ7TQ!sT;!#L['!#Le,!#Hf'!$9@4!#~m?n20110000102!s/$!s'$!sP&!sF$1!sFB0!sF~!tN;Q1F!&Uz%9be!%6i&!s+$!%F~$2fSg022WS9cQ1GQ1H!&m-+aO3S9dO1S9eQ1Gg00Hcf0f\O2i2N1i!sd$Ng03;`Q9e!&Wq&g03=Efaf^f\fXO4fW!|F'!#4;3!&,W-0O2S9!%~/+!#3Q0!sO&9!%}?&!&Xe/!sz1!sd$!&RM$!sq8!sF-!$;S$2zf0Q2s!|>$}Q39!|G&38!s/$~Q37Q2{Q30Q36!#8R+!y%,Q2w!sa?4b!sa%!s/$1Q35!ss$2Q34!#9G0!yz00!x26!x%:O8Q1Hf`O1fRO6Q9c!w/$KQ1LQ9dO1O1S9g!s9$MQ1Ef\Q2SQ1VQ!&N>,f0O2O5i2O1z!sw$Og02K4S9hQ1EfZf\f[!sZ5Q9g!wG$TQ2SQ2jQ1VO1S9iQ!&J_0Q2S!xM'Q2SQ9iO2S9j!#;-%S9k!sO'Z!sO+9j!#;2/S9lO!#;5;!s[/!$B<:!t#0!$B=<!sq0!#;20!sh0!$B?;!sL0!$B@9!t30!$BA9!sJ0!$BB3!t40!$BC3!wQ$!#;%'Q9i!#;&%m!sM6eO3Q!s?'!#:}H!s]$!#:~/Q9iQ2kO3S9nO!#Et@!sb$l!th0!#:~+o!sc%!s$5Q2{Q9kQ9lQ!%J16CQ1!~s$S9p!%I|+!%IeVQQ3RQ!&Ab'!%J:GY!%H@&!{7$qO3S9r!sl$Z!&BP,!%HG>!w'&1]f0Q3!&xK+3b!sy$Q!&;T$!%Gg$f0Q2LO1!%GO$Q9ke!#33%-!&He%g02TaQ3Ag02U!s'$mS9s!s>%VVS9t!sL$TO2Q!s<$Q!s7&!&tl$O2!s6'SO2O3O3g02W?O2!w4'O3S9u!%ND2!s+$4cf2Q!&I@/!s2'S9v!%NTug02XmS9w!u9$!s+$3\!wK&3vO2S9xO3S9y!%N+&K!%Nr'Q!wX&g02XI!t-7f4O6S9z!%NR-G!%PC[!s+%!tR%:O2Q9xO3!yB'P!tb+!&E<&!t@,!t%@!se%^O2S9{!zj0O8!%OGHi2P4__p!#8}$P!yP+!#4q&IQ2If!vf'|!v[$f0!&A`+!&vC$2:!sG$!u=$!s@+^Q1Nf2!&Cs$9}O!&PC/!%Oe3Pf0Q3y!#8,'Q2Lf2f?O!&AD$>!td,!z0-!ya\9z!~SG9y!%T?5!xkW\Q3Rg02LFS9~!wy-|O2S:0Q13!&op$3!xeP!#3X$!sv%:0Q1;O3S:1!xhR!x`5f2!#3|$9|!#95$]f2Q2!%sv+9}!#40$!&yK$2^O2S:2!xGGx!xG26!xG'!#:M%:2O2eg03>jp,1v!#DI'5O<!#@:$f`O1O1fQO6fPfOfNfMfLfKg03@E!sW1Q1\!#:G,MQ1Ef!zb%!#>T'aO2S:3Q1Vf0O5i2Q2m!#J5$QO2!#A;+]Q1V!#>d'O!#:K%!s~2^Q!sm+!sg'S:4!tC+!sj3Q:4f0!sj3`!sj5!sI3a!sI3!s>+!t04!s`2b!t'5!wj%f0!sK,c!sK,!s8&d!t#4g02g7!t%0e!t%3f2Q!#D@$cfefd!sD&2f`f]Q:3Q9iQ!#X-0Q:3!yk+!sF$O2S:5!#X12!sL+:5!#X2I!sX/!#X3%:6!#C~5!t#/!#C~=!st/!#C~1!sh/!#C~<!sL/!#C~:!t3/!#C~:!sJ/!#C~4!t4/!#C~4:!&ny%!#Cp3:3!#CpW:3!#Cp+!#CbD:!&ne%!#CO8S:7O2S:8!#W4':8Q2{Q:6Q:!z/$!#C^2!#CTh!%eS1aO2O3S:9!#CjM:9Q9qO3S::Q3RQ!%e&,!#C_L!%d\$aO2S:!&2R'Q:;!#6_%Nf0Q1yO2S:<O!#Cs-!{O'!#Cy':6!#Cy%O3!vOC!#:ZU9{g02F6S:=!#Ab+!#:?I{Q3RQ!vs+!#:/B!wO$hQ!#>u'!#7O&>O!%gV/!ux-fQO2!#9:&!unt4dQ:=!#<M,3Q1~!#=:S!y3%!#=+,!y3FsQ:<Q2!#XE'Q:>!y#%!#<U/!v#2M!v#,!~b$:2O2ef1O<O4i2R2_!#^/$Ri2S2Cm!s2$S!#7[%1f0O2!#VM,12112!&n1'F!sF20012!s/&!t>$2OHi2T3Fa!~U%Ti2U3Fa!#Dv$U!sbBFi2V4Csp!&4k$Vi2W4Csp!#We$W!sb?0!sb$X4Csp!tE%X!sTEY4Cs!#F^%Y!sT'!#^E%!tf6Z3CZ!tW%Zi2[3CZ!t6%[!t6E\3CZ!t5%\!uuE]4Cin!$bK$]i2^4Cs1!t7%^i2_3Cn!%NL$_i2`4Hrng!s4$`i2a3Ci!'-7$ai2b3Cnx!s3$bi2c4Eput!s4$ci2d3Ews!s3$di2e4Hstk!s4$ei2f2D!#cR$fi2g4Hinv!s4$gi2h2HG!s2$hi2i2HA!s2$ii2j2H!#eu$ji2k1C!s1$ki2l1!#\X$li2m2M'!s2$mi2n1!sS%ni2o3I0!s>%oi2p2I!vI%pi2q2i!s>%qi2r2w!s2%ri2s1b!s1$so").
Qed.

  (** the form with in()'s state unchanged: the change also misses the ctx's in_n / served cells *)
  Lemma ibmem_gen : forall (b : ibst) (w' : iw) (I0 I0' : Z) (M M' : word -> option byte) (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_nx a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    w_s w' = w_s (b_w b) -> ir_put (w_r w') = ir_put (w_r (b_w b)) ->
    cell s6a_segs M' (NF + 32) 8 (I0' + ir_next (w_r w')) ->
    cells s6a_segs M' (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    (0 <= ir_have (w_r w')
     /\ (ir_have (w_r w') = 0
         \/ (NIN <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= NIN + NN)
         \/ (INP <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= INP + INN))) ->
    IBMEM v (bset_w b w') I0' M'.
  Proof.
    intros b w' I0 I0' M M' F C HM HA HG Hinv DJ Hstk Ews Eput Cnx Cin Hrng.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bm_ctx _ _ _ _ HM) as (_ & C8 & C12 & _).
    apply (ibmem_gen2 b w' (b_i b) I0 I0' M M' F C HM HA HG); try assumption.
    - intros a n H. apply DJ. unfold ib_rd_g, ib_rd_nx in *.
      destruct H as [H|[H|[H|[H|[H|H]]]]]; [tauto | tauto | tauto | tauto | | tauto].
      right; right; right; right; left. lia.
    - eapply cell_agree_out; [exact HA | apply DJ; right; right; right; right; left; zl | lia | zl | exact C8].
    - eapply cell_agree_out; [exact HA | apply DJ; right; right; right; right; left; zl | lia | zl | exact C12].
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; right; right; left; lia | lia | lia | lia
                              | exact Hc].
  Qed.

  (** any change that misses every range IBMEM reads keeps IBMEM (the walk state unchanged) *)
  Lemma ibmem_agree : forall (b : ibst) (I0 : Z) (M M' : word -> option byte) (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    IBMEM v b I0 M'.
  Proof.
    intros b I0 M M' F C HM HA HG Hinv DJ Hstk.
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    assert (Eb : bset_w b (b_w b) = b) by (destruct b; reflexivity).
    rewrite <- Eb. apply (ibmem_gen b (b_w b) I0 I0 M M' F C HM HA HG Hinv); [| exact Hstk | reflexivity | reflexivity | | |].
    - intros a n H. apply DJ. unfold ib_rd_nx, ib_rd in *.
      destruct H as [H|[[]|H]]; [left; exact H | right; right; exact H].
    - eapply cell_agree_out; [exact HA | apply DJ; right; left; unfold IB_NFR in *; zl | lia | unfold IB_NFR in *; zl
                             | exact (bm_next _ _ _ _ HM)].
    - pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & [Hh | [Hh | Hh]]).
      + intros i Hi. rewrite Hh in Hi. lia.
      + eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; right; right; right; left; lia
                                | lia | lia | lia | exact (bm_in _ _ _ _ HM)].
      + eapply cells_agree_out; [exact HA | apply DJ; right; right; right; right; right; right; left; lia
                                | lia | lia | lia | exact (bm_in _ _ _ _ HM)].
    - exact (bm_inrng _ _ _ _ HM).
  Qed.

  Local Lemma disj_two : forall p1 l1 p2 l2 a n,
    (forall x, a <= x < a + n -> ~ (p1 <= x < p1 + l1)) -> (forall x, a <= x < a + n -> ~ (p2 <= x < p2 + l2)) ->
    disj_franges [(p1, l1); (p2, l2)] a n.
  Proof. intros p1 l1 p2 l2 a n H1 H2 x Hx [H|[H|[]]]; [exact (H1 x Hx H) | exact (H2 x Hx H)]. Qed.

  (* a client range [a0, a0 + n0) holds no shadow byte of another amem range [P, P + L) (ShadowSym.shadow_rng_apart,
     read the other way) *)
  Lemma no_shadow_in : forall a0 n0 P L x, amem_rng a0 n0 -> amem_rng P L -> 0 < L -> a0 <= x < a0 + n0 ->
    ~ (shadow_of P <= x < shadow_of P + Z.of_nat (nshz P L)).
  Proof.
    intros a0 n0 P L x Ha HP HL Hx Hs. apply (ShadowSym.shadow_rng_apart a0 n0 P L Ha HP HL x Hs). left. exact Hx.
  Qed.

  (** a callee's run (it may change its stack [CSP - IB_CSTK, CSP) and that stack's shadow, StackA.stk_out, and gives
      stk_shz0 back) keeps IBMEM *)
  (* every range IBMEM reads is apart from the callees' stack and its shadow *)
  Lemma ib_rd_cstk : ibctx v -> forall a n, ib_rd a n -> disj_franges (StackA.stk_out (bc_CSP v) IB_CSTK) a n.
  Proof.
    intros C.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (shadow_of_range (bc_CSP v - IB_CSTK) ltac:(unfold IB_CSTK in *; lia)) as RshC.
    unfold StackA.stk_out.
    intros a n Hrd. apply disj_two.
    - (* the callees' stack itself *)
      intros x Hx Hin.
      destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
      + pose proof (bx_d_fC v C). unfold IB_CSTK in *. lia.
      + pose proof (bx_d_NC v C). unfold IB_CSTK, IB_NFR in *. lia.
      + exact (proj1 (bx_d_sZ v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sS v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sC v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sW v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sI v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (bx_d_sN v C x ltac:(lia)) ltac:(lia)).
      + unfold RODA_LO, RODA_HI, IB_CSTK in *. lia.
      + destruct H as [-> ->]. unfold A_SHGOT, IB_CSTK in *. lia.
      + destruct H as [-> ->]. unfold A_SHVAR, IB_CSTK in *. lia.
      + destruct H as (P & len & HinP & HL & -> & ->).
        assert (AmP : amem_rng P len).
        { unfold ib_shz_rngs in HinP. cbn in HinP.
          repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
        apply (ShadowSym.shadow_rng_apart (bc_CSP v - IB_CSTK) IB_CSTK P len Am_C AmP HL x Hx).
        cbn [in_franges]. left. exact Hin.
      + destruct H as [-> ->]. apply (shadow_apart (bc_NF v) IB_NFR (bc_CSP v - IB_CSTK) IB_CSTK (bc_NF v + 32)
                                   Am_N Am_C ltac:(unfold IB_NFR; lia)). lia.
    - (* the callees' stack's shadow *)
      intros x Hx Hin.
      assert (HCL : 0 < IB_CSTK) by (unfold IB_CSTK; lia).
      destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
      + exact (no_shadow_in _ _ _ _ x Am_F Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_N Am_C HCL ltac:(unfold IB_NFR; lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_Z Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_S Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_P Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_W Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_I Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_in _ _ _ _ x Am_n Am_C HCL ltac:(lia) Hin).
      + unfold SHB, RODA_LO, RODA_HI in *. lia.
      + destruct H as [-> ->]. exact (no_shadow_in _ _ _ _ x Am_g Am_C HCL ltac:(lia) Hin).
      + destruct H as [-> ->]. exact (no_shadow_in _ _ _ _ x Am_v Am_C HCL ltac:(lia) Hin).
      + destruct H as (P & len & HinP & HL & -> & ->).
        pose proof (bx_sh_Cx v C P len) as Hx'.
        assert (HinP' : (P, len) = (bc_ZP v, 112) \/ (P, len) = (bc_S v, 7176) \/ (P, len) = (bc_CP v, 48)
                        \/ (P, len) = (bc_W v, bc_WN v) \/ (P, len) = (bc_INP v, bc_INN v)
                        \/ (P, len) = (bc_NIN v, bc_NN v) \/ (P, len) = (IB_LENFIX, 2048)
                        \/ (P, len) = (IB_DISTFIX, 128) \/ (P, len) = (IB_ORDER, 38)).
        { unfold ib_shz_rngs in HinP. cbn in HinP.
          repeat (destruct HinP as [HinP|HinP]; [symmetry in HinP; tauto|]). contradiction. }
        specialize (Hx' HinP'). lia.
      + destruct H as [-> ->].
        pose proof (bx_sh_CN v C) as Hcn.
        assert (E : shadow_of (bc_NF v + 32) = shadow_of (bc_NF v) + 4).
        { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (Hm : bc_NF v mod 8 = 0).
          { rewrite <- (Z.mod_mod (bc_NF v) 8) by lia.
            replace (bc_NF v) with (32 * (bc_NF v / 32) + bc_NF v mod 32) by (symmetry; apply Z.div_mod; lia).
            rewrite CNF3. Z.div_mod_to_equations. lia. }
          rewrite (Z.div_mod (bc_NF v) 8) at 1 by lia. rewrite Hm, Z.add_0_r.
          replace (8 * (bc_NF v / 8) + 32) with ((bc_NF v / 8 + 4) * 8) by lia.
          rewrite Z.div_mul by lia. lia. }
        lia.
  Qed.

  Lemma ibmem_cstk : forall (b : ibst) (I0 : Z) (M M' : word -> option byte),
    ibctx v -> IBMEM v b I0 M ->
    agree_out (StackA.stk_out (bc_CSP v) IB_CSTK) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    IBMEM v b I0 M'.
  Proof.
    intros b I0 M M' C HM HA HG Hinv Hstk.
    exact (ibmem_agree b I0 M M' _ C HM HA HG Hinv (ib_rd_cstk C) Hstk).
  Qed.

  (** a store inside the callees' stack (in()'s and out()'s ra slot) keeps IBMEM *)
  Lemma ibmem_cslot : forall (b : ibst) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    ibctx v -> IBMEM v b I0 M ->
    bc_CSP v - IB_CSTK <= a -> a + Z.of_nat (length bs) <= bc_CSP v ->
    IBMEM v b I0 (wbytes M (zw a) bs).
  Proof.
    intros b I0 M a bs C HM H1 H2.
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & _).
    assert (HCL : 0 < IB_CSTK) by (unfold IB_CSTK; lia).
    assert (HA : agree_out [(a, Z.of_nat (length bs))] M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | unfold IB_CSTK in *; lia | lia |].
      intros x Hx. cbn [in_franges]. lia. }
    apply (ibmem_cstk b I0 M _ C HM).
    - intros x Hx. apply HA. intros Hin. apply Hx. unfold StackA.stk_out. cbn [in_franges] in *. lia.
    - intros x Hx. apply wbytes_grows, Hx.
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | unfold IB_CSTK in *; lia | lia |].
      intros x Hx. apply (bm_map_cs _ _ _ _ HM). lia.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in (bc_CSP v - IB_CSTK) IB_CSTK (bc_CSP v - IB_CSTK) IB_CSTK y Am_C Am_C HCL); [lia | exact Hy].
  Qed.

  (** r5: a store of left into its frame slot FA + 376 keeps IBMEM *)
  Lemma ib_rd_f400 : ibctx v -> forall a n, ib_rd a n -> disj_franges [(FA + 376, 8)] a n.
  Proof.
    intros C.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    unfold IB_NFR, IB_SAVE in *.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + lia.
    + pose proof (bx_d_fN v C). unfold IB_NFR in *. lia.
    + exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sW v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sN v C x ltac:(lia))) ltac:(lia)).
    + lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in FA (sp - FA) P len x Am_F AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) 64 FA (sp - FA) (bc_NF v + 32) Am_N Am_F ltac:(lia)). lia.
  Qed.

  Lemma ibmem_f400 : forall (b : ibst) (I0 : Z) (M : word -> option byte) (x : Z),
    ibctx v -> IBMEM v b I0 M -> IBMEM v b I0 (wbytes M (zw (FA + 376)) (Z_to_le_bytes 8 x)).
  Proof.
    intros b I0 M x C HM.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (bx_am v C) as (Am_C & Am_F & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2. unfold IB_SAVE in *.
    assert (HA : agree_out [(FA + 376, 8)] M (wbytes M (zw (FA + 376)) (Z_to_le_bytes 8 x))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
    apply (ibmem_agree b I0 M _ _ C HM HA (fun y Hy => wbytes_grows _ _ _ y Hy)); [| exact (ib_rd_f400 C) |].
    { apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_f _ _ _ _ HM). cbn in Hy. lia. }
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    eapply stk_shz0_agree; [exact HA | | exact Stk].
    intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    apply (no_shadow_in FA (sp - FA) (bc_CSP v - IB_CSTK) IB_CSTK y Am_F Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
  Qed.

  (* every range IBMEM reads but `next`'s slot is apart from that slot *)
  Lemma ib_rd_next : ibctx v -> forall a n, ib_rd_nx a n -> disj_franges [(NF + 32, 8)] a n.
  Proof.
    intros C.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    unfold IB_NFR in *.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + pose proof (bx_d_fN v C). unfold IB_NFR in *. lia.
    + exact (proj2 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sW v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sI v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + exact (proj2 (proj2 (bx_d_sN v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in (bc_NF v) 64 P len x Am_N AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) 64 (bc_NF v) 64 (bc_NF v + 32) Am_N Am_N ltac:(lia)). lia.
  Qed.

  (** in() answered nothing: next = NULL (the store at `next`'s slot), have = 0, ret = rc *)
  Lemma ibmem_null : forall (b : ibst) (I0 : Z) (M : word -> option byte) (rc : Z),
    ibctx v -> IBMEM v b I0 M ->
    IBMEM v (mkB (set_ret (null_in (b_w b)) rc) (b_i b) (b_o b)) 0 (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 0)).
  Proof.
    intros b I0 M rc C HM.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    unfold IB_NFR in *.
    assert (HA : agree_out [(NF + 32, 8)] M (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 0))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. lia. }
    change (mkB (set_ret (null_in (b_w b)) rc) (b_i b) (b_o b)) with (bset_w b (set_ret (null_in (b_w b)) rc)).
    apply (ibmem_gen b _ I0 0 M _ _ C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_N _ _ _ _ HM). unfold IB_NFR. cbn in Hy. lia.
    - exact (ib_rd_next C).
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in (bc_NF v) 64 (bc_CSP v - IB_CSTK) IB_CSTK y Am_N Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
    - reflexivity.
    - reflexivity.
    - cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_next].
      apply cell_write_same; lia.
    - cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have].
      intros i Hi. lia.
    - cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_next].
      split; [lia | left; reflexivity].
  Qed.

  (* every range IBMEM reads but the ctx's in_n / served cells is apart from the served cell *)
  (* a store into the state block, or into strm->msg, misses every range of ib_rd_sw *)
  Lemma ib_rd_sw_S : ibctx v -> forall o len a n, 0 <= o -> o + len <= 7176 -> ib_rd_sw a n ->
    disj_franges [(S + o, len)] a n.
  Proof.
    intros C o len a n Ho Hl Hrd. pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_o_S v C) as OS.
    intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(lia)).
    + pose proof (bx_d_ZS v C). lia.
    + pose proof (bx_d_SC v C). lia.
    + pose proof (bx_d_IS v C). lia.
    + pose proof (bx_d_NS v C). lia.
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len' & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len').
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in S 7176 P len' x Am_S AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR S 7176 (bc_NF v + 32) Am_N Am_S ltac:(unfold IB_NFR; lia)). lia.
  Qed.

  Lemma ib_rd_sw_Z48 : ibctx v -> forall a n, ib_rd_sw a n -> disj_franges [(ZP + 48, 8)] a n.
  Proof.
    intros C a n Hrd. pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_o_Z v C) as OZ.
    intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia)).
    + lia.
    + pose proof (bx_d_ZC v C). lia.
    + pose proof (bx_d_IZ v C). lia.
    + pose proof (bx_d_NZ v C). lia.
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len' & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len').
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in ZP 112 P len' x Am_Z AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR ZP 112 (bc_NF v + 32) Am_N Am_Z ltac:(unfold IB_NFR; lia)). lia.
  Qed.

  Lemma disj_cons : forall a1 n1 a2 n2 a n, disj_franges [(a1, n1)] a n -> disj_franges [(a2, n2)] a n ->
    disj_franges [(a1, n1); (a2, n2)] a n.
  Proof.
    intros a1 n1 a2 n2 a n H1 H2 x Hx [H|[H|[]]]; [exact (H1 x Hx (or_introl H)) | exact (H2 x Hx (or_introl H))].
  Qed.

  (** an arm that stores only into the state block and strm->msg: IBMEM for any new model state whose state block /
      window are restated (ib_sfields) and whose input and put are the old ones *)
  Lemma ibmem_sstore : forall (b : ibst) (w' : iw) (I0 : Z) (M M' : word -> option byte),
    ibctx v -> IBMEM v b I0 M ->
    (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word, ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) -> M' x = M x) ->
    ib_sfields (w_s w') M' -> (exists ma, cell s6a_segs M' (ZP + 48) 8 ma) ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 M'.
  Proof.
    intros b w' I0 M M' C HM HG HO SF Cmsg Ep En Eh Ei.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    unfold IB_NFR in *.
    assert (HA : agree_out [(S, 7176); (ZP + 48, 8)] M M').
    { intros x Hx. apply HO; intros Hin; apply Hx; cbn [in_franges]; lia. }
    (* the old IBMEM's cells outside the stores *)
    assert (DjF : forall a n, (forall x, a <= x < a + n -> ~ (S <= x < S + 7176) /\ ~ (ZP + 48 <= x < ZP + 56)) ->
                    disj_franges [(S, 7176); (ZP + 48, 8)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct (H x Hx) as (H1 & H2). lia. }
    change (bset_w b w') with (mkB w' (b_i b) (b_o b)).
    apply (ibmem_gen3 b w' (b_i b) I0 I0 M M' _ C HM HA HG).
    - apply (mem_inv_agree _ M M' HA); [| exact (bm_inv _ _ _ _ HM)].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[Hx|[]]];
        [apply (bm_map_S _ _ _ _ HM) | apply (bm_map_Z _ _ _ _ HM)]; lia.
    - intros a n H. apply disj_cons; [|exact (ib_rd_sw_Z48 C a n H)].
      pose proof (ib_rd_sw_S C 0 7176 a n ltac:(lia) ltac:(lia) H) as H0. rewrite Z.add_0_r in H0. exact H0.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + apply (no_shadow_in S 7176 (bc_CSP v - IB_CSTK) IB_CSTK y Am_S Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
      + apply (no_shadow_in ZP 112 (bc_CSP v - IB_CSTK) IB_CSTK y Am_Z Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
    - exact SF.
    - rewrite Ep. pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
      pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_put _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [exact (fun H => proj1 (proj2 (bx_d_sS v C x H)) ltac:(lia))
             | exact (fun H => proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia))].
    - rewrite En. eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                                         | exact (bm_next _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [exact (fun H => proj2 (proj2 (bx_d_sS v C x H)) ltac:(unfold IB_NFR; lia))
             | exact (fun H => proj2 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(unfold IB_NFR; lia))].
    - rewrite En, Eh, Ei. pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
      pose proof (bx_d_IS v C). pose proof (bx_d_NS v C). pose proof (bx_d_IZ v C). pose proof (bx_d_NZ v C).
      destruct Hr as [Hr | [Hr | Hr]].
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. split; lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. split; lia.
    - rewrite En, Eh. exact (bm_inrng _ _ _ _ HM).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _). pose proof (bx_d_SC v C). pose proof (bx_d_ZC v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C8].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. split; lia.
    - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _). pose proof (bx_d_SC v C). pose proof (bx_d_ZC v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C12].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. split; lia.
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      pose proof (bx_d_IS v C). pose proof (bx_d_IZ v C).
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Hc].
      apply DjF. intros x Hx. split; lia.
    - exact Cmsg.
  Qed.

  (** r5: a store of W + p into put's frame slot: IBMEM for the walk state with put = p (STORED's end).
      zlib 1.4 (unit-d           ): the slot is FA + 328; the lemma keeps its 1.3.1 name so its callers need not change *)
  Lemma ib_rd_sw_f288 : ibctx v -> forall a n, ib_rd_sw a n -> disj_franges [(FA + 328, 8)] a n.
  Proof.
    intros C.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    unfold IB_NFR, IB_SAVE in *.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + lia.
    + exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sN v C x ltac:(lia))) ltac:(lia)).
    + lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in FA (sp - FA) P len x Am_F AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) 64 FA (sp - FA) (bc_NF v + 32) Am_N Am_F ltac:(lia)). lia.
  Qed.

  Lemma ibmem_put : forall (b : ibst) (I0 : Z) (M : word -> option byte) (p : Z),
    ibctx v -> IBMEM v b I0 M -> 0 <= W + p < 2 ^ 63 ->
    IBMEM v (bput b p) I0 (wbytes M (zw (FA + 328)) (Z_to_le_bytes 8 (W + p))).
  Proof.
    intros b I0 M p C HM Hp.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_am v C) as (Am_C & Am_F & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (HA : agree_out [(FA + 328, 8)] M (wbytes M (zw (FA + 328)) (Z_to_le_bytes 8 (W + p)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
    assert (DjF : forall a n, (forall x, a <= x < a + n -> ~ (FA <= x < bc_sp v)) -> disj_franges [(FA + 328, 8)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. apply (H x Hx). lia. }
    change (bput b p) with (mkB (setput (b_w b) p) (b_i b) (b_o b)).
    apply (ibmem_gen3 b (setput (b_w b) p) (b_i b) I0 I0 M _ _ C HM HA (fun y Hy => wbytes_grows _ _ _ y Hy));
      [| exact (ib_rd_sw_f288 C) | ..].
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_f _ _ _ _ HM). cbn in Hy. lia.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in FA (bc_sp v - FA) (bc_CSP v - IB_CSTK) IB_CSTK y Am_F Am_C ltac:(unfold IB_CSTK; lia));
        [lia | exact Hy].
    - cbn [setput w_s wset_r]. apply (sf_agree _ M _ _ C (ibmem_sf b I0 M HM) HA).
      intros a n H. apply DjF. intros x Hx.
      destruct H as [H|H]; [exact (proj1 (proj2 (bx_d_sS v C x ltac:(lia)))) | exact (proj1 (proj2 (bx_d_sW v C x ltac:(lia))))].
    - cbn [setput w_r wset_r irset_put ir_put]. apply cell_write_same; lia.
    - cbn [setput w_r wset_r irset_put ir_next].
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_next _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. pose proof (bx_d_fN v C). unfold IB_NFR in *. lia.
    - cbn [setput w_r w_c wset_r irset_put ir_next ir_have].
      pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
      pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
      destruct Hr as [Hr | [Hr | Hr]].
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. exact (proj1 (proj2 (bx_d_sN v C x ltac:(lia)))).
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia)))).
    - cbn [setput w_r wset_r irset_put ir_next ir_have]. exact (bm_inrng _ _ _ _ HM).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C8].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia)))).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C12].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia)))).
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Hc].
      apply DjF. intros x Hx. exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia)))).
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cm].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia)))).
  Qed.

  Lemma ib_rd_cp12 : ibctx v -> forall a n, ib_rd_g a n -> disj_franges [(CP + 12, 4)] a n.
  Proof.
    intros C. pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_o_C v C) as OC.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(lia)).
    + pose proof (bx_d_ZC v C). lia.
    + pose proof (bx_d_SC v C). lia.
    + lia.
    + pose proof (bx_d_CW v C). lia.
    + pose proof (bx_d_IC v C). lia.
    + pose proof (bx_d_NC' v C). lia.
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in CP 48 P len x Am_P AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR CP 48 (bc_NF v + 32) Am_N Am_P ltac:(unfold IB_NFR; lia)). lia.
  Qed.


  (** in() served bs (it had nothing left, have = 0): its ra slot, served = 1, next = INP; the walk state refills *)
  Lemma ibmem_pull : forall (b : ibst) (I0 : Z) (M : word -> option byte) (bs : list Z) (rav : Z),
    ibctx v -> IBMEM v b I0 M -> ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
    IBMEM v (mkB (refill (b_w b) bs) (true, bs) (b_o b)) INP
      (wbytes (wbytes (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 rav)) (zw (CP + 12)) (Z_to_le_bytes 4 1))
              (zw (NF + 32)) (Z_to_le_bytes 8 INP)).
  Proof.
    intros b I0 M bs rav C HM Hh0 Hbi Hne.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & _).
    pose proof (ibmem_cslot b I0 M (bc_CSP v - 8) (Z_to_le_bytes 8 rav) C HM
                  ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
    set (M1 := wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 rav)) in *.
    set (M2 := wbytes M1 (zw (CP + 12)) (Z_to_le_bytes 4 1)).
    set (M' := wbytes M2 (zw (NF + 32)) (Z_to_le_bytes 8 INP)).
    unfold IB_NFR in *.
    assert (HA : agree_out [(CP + 12, 4); (NF + 32, 8)] M1 M').
    { intros x Hx. subst M' M2. cbn [in_franges] in Hx.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; try lia;
        reflexivity. }
    pose proof (bm_ctx _ _ _ _ HM1) as (_ & C8 & _). rewrite Hbi in C8. cbn [snd] in C8.
    destruct (bm_inp _ _ _ _ HM1 ltac:(rewrite Hbi; reflexivity)) as (Hlen & Minc). rewrite Hbi in Hlen, Minc.
    cbn [snd] in Hlen, Minc.
    assert (DJF : forall a n, ib_rd_g a n -> disj_franges [(CP + 12, 4); (NF + 32, 8)] a n).
    { intros a n H. apply disj_cons; [exact (ib_rd_cp12 C a n H)|].
      apply (ib_rd_next C). unfold ib_rd_g, ib_rd_nx in *.
      destruct H as [H|[H|[H|[H|[H|H]]]]]; [tauto | tauto | tauto | tauto | | tauto].
      right; right; right; right; left. lia. }
    assert (Erest : rest_in (b_w b) = []) by (unfold rest_in; rewrite Hh0; reflexivity).
    apply (ibmem_gen2 b (refill (b_w b) bs) (true, bs) I0 INP M1 M' _ C HM1 HA
             (fun x Hx => wbytes_grows _ _ _ x (wbytes_grows _ _ _ x Hx))); [| exact DJF | ..].
    - subst M' M2. apply mem_inv_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia |].
      + apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM1) | lia | rewrite length_Z_to_le_bytes; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_C _ _ _ _ HM1). cbn in Hy. lia.
      + intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply wbytes_grows, (bm_map_N _ _ _ _ HM1).
        unfold IB_NFR. cbn in Hy. lia.
    - pose proof (bm_sh _ _ _ _ HM1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + apply (no_shadow_in CP 48 (bc_CSP v - IB_CSTK) IB_CSTK y Am_P Am_C ltac:(unfold IB_CSTK; lia)); [lia | exact Hy].
      + apply (no_shadow_in (bc_NF v) 64 (bc_CSP v - IB_CSTK) IB_CSTK y Am_N Am_C ltac:(unfold IB_CSTK; lia));
          [lia | exact Hy].
    - reflexivity.
    - reflexivity.
    - unfold refill. rewrite Erest. cbn [app w_r wset_r wset_c irset_have irset_next ir_next].
      subst M'. rewrite Z.add_0_r. apply cell_write_same; lia.
    - unfold refill. rewrite Erest. cbn [app w_r w_c wset_r wset_c irset_have irset_next icset_input ir_next ir_have
                                         ic_input].
      intros j Hj. cbv beta. rewrite Z.add_0_r, Z.add_0_l.
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat]; lia | apply Minc; lia].
      apply DJF. right; right; right; right; right; right; left. cbn [Z.of_nat Pos.of_succ_nat]. lia.
    - unfold refill. rewrite Erest. cbn [app w_r wset_r wset_c irset_have irset_next ir_next ir_have].
      unfold zlength in *. split; [lia | right; right; lia].
    - eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C8].
      apply disj_cons; [intros x Hx Hin; cbn [in_franges] in Hin; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia|].
      apply (ib_rd_next C). right; right; right; right; left. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    - cbn [fst]. subst M' M2. apply cell_write_other; [apply cell_write_same; lia | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; try lia.
      pose proof (proj2 (proj2 (bx_d_sC v C (CP + 12) ltac:(lia)))) as H1.
      pose proof (proj2 (proj2 (bx_d_sC v C (CP + 15) ltac:(lia)))) as H2. unfold IB_NFR in *. lia.
    - cbn [fst]. intros H. discriminate H.
  Qed.
End Mem.

(** ** PULLBYTE's run (have <> 0): one byte off the unread input; the machine's next (NF + 32) moves with it (IbLib6p's
    pull1, model only) *)
Definition pull1 (w : iw) : iw :=
  wset_r w (mkIR (ir_next (w_r w) + 1) (wrap32 (ir_have (w_r w) - 1)) (ir_put (w_r w)) (ir_left (w_r w))
                 (wrap64 (ir_hold (w_r w) + shl64 (arr_get (ic_input (w_c w)) (ir_next (w_r w))) (ir_bits (w_r w))))
                 (wrap32 (ir_bits (w_r w) + 8)) (ir_in (w_r w)) (ir_out (w_r w)) (ir_ret (w_r w))).

Section Pull1.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_pull1 : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> 0 < ir_have (w_r (b_w b)) ->
    IBMEM v (bset_w b (pull1 (b_w b))) I0
      (wbytes M (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
  Proof.
    intros b I0 M HM Hh.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    unfold IB_NFR in *.
    assert (HA : agree_out [(bc_NF v + 32, 8)] M
                   (wbytes M (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. lia. }
    pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hrng).
    pose proof (bm_in _ _ _ _ HM) as Cin.
    assert (Hhb : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Hrng as [Hr|[Hr|Hr]]; lia).
    apply (ibmem_gen v b _ I0 I0 M _ _ C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| exact (ib_rd_next v C) | ..].
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_N _ _ _ _ HM). unfold IB_NFR. cbn in Hy. lia.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      pose proof (bx_am v C) as (Am_C & _ & Am_N & _).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in (bc_NF v) 64 (bc_CSP v - IB_CSTK) IB_CSTK y Am_N Am_C ltac:(unfold IB_CSTK; lia));
        [lia | exact Hy].
    - reflexivity.
    - reflexivity.
    - unfold pull1. cbn [w_r wset_r ir_next]. rewrite Z.add_assoc. apply cell_write_same; lia.
    - unfold pull1. cbn [w_r w_c wset_r ir_next ir_have]. rewrite wrap32_id by lia.
      intros j Hj. pose proof (Cin (j + 1) ltac:(lia)) as Cj. cbv beta in Cj |- *.
      replace (I0 + (ir_next (w_r (b_w b)) + 1) + 1 * j) with (I0 + ir_next (w_r (b_w b)) + 1 * (j + 1)) by lia.
      replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (j + 1)) by lia.
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat]; lia | exact Cj].
      apply (ib_rd_next v C). cbn [Z.of_nat Pos.of_succ_nat].
      destruct Hrng as [Hr|[Hr|Hr]]; [lia | do 7 right; left; lia | do 6 right; left; lia].
    - unfold pull1. cbn [w_r wset_r ir_next ir_have]. rewrite wrap32_id by lia.
      split; [lia|]. destruct Hrng as [Hr|[Hr|Hr]]; [lia | right; left; lia | right; right; lia].
  Qed.
End Pull1.
End FXG.
