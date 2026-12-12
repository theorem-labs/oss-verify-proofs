(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, A-CTX (g-residue,           ): IBMEM across the model's register-only changes and across any memory change
   that misses every range IBMEM reads (            's, ASan twin). ib_rd lists those ranges: the client ranges (the
   frame, `next`, the z_stream, the state, the ctx, the window, both inputs, the image's read-only part, the shadow
   base's two cells) and the shadow ranges of the shadow facts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbMem6a () := KReplay.lz_vm "#$^jC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24J6BA7IbCtx6a4ibstI:!sxT8ZlibSpec6zmodel<InflateState2iw00C9!s{T7DslSpec8ZArmsGen7ib_instI!srf8ib_outst00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option!w+X2E16MemRel7frangesI!yho5ibctx00!s{qIBMEM!ueb9!s7$_outC!vv15Logic3notI!s?72eq!xa/!wQ:2!tjV3Lib3Mem7mem_inv!~9c3D6A6Segs6a8s6a_segsC>!wNiMem6a3FXG3Mem9ib_rd_swo!wX`<disj_!zD&C;!twa6StackA8stk_shz0!#5~o6bc_CSP!szp7IB_CSTK!whx:ib_sfieldsC!#8,q3w_s!|7:x!}Yb4cellC56Stdlib6ZArith6BinInt1Z3add!wHp5fa_of!syqbc_sp!#8o=Z!#8JH1!#3w;3nat!sj/!sE71!uJtNF!y]s7ir_next!z]vr!zC`5cells!uewhave!s~f6ZIface7arr_ge!v_t8ic_inpu!w`wc!#3?73and00!~V<2le!|_@1!#4<8or0!#8StNIN!|juN!tutINP!szv!uquCP!{vnzlengthC!#5q;snd!#Gy;4bool!#J:-!sF3list00!t'=fstK!t'A2!ubm;arr_of_list!w[tZP!#N{f9ibo_total!stlcalls!stg;ibo_stopped!svg5ibo_h!wOrx_sp!#EGsSAVE!#6g=t!#B[<pow!sC<6moduloK!{Fe7InfBack3bs!#@Utx_Z!#5mp4bx_S!sxrc!sxr5bx_C!umuW!umtW!#4wsW!#<Grx!#<Gux!#?:ux_NF!tuqIB_NFR!szp<fa_of_bounds!#3~<sub!#HZts_mode!s~wlas!#H`us_wsize!t#x!#K\i!t#09is_window!#JcsLE!|<q:ib_codeptr!tzs:is_lenc!z%v;is_dist!t&w!u,&bits!u,{bits!#n5r7!x4&00K!t${1!}7wcodes!#7Tpibarr!szq:roda_clea!|5g!#Cm+_w!suqi!suqo!#HPpibframe!s{p8ibshadow!#^4_6mappe!#e6c3D6A8RtCellsA9rt_c!s0$!s}hCallee6a8!sL$winK!#Alo!#sj$!#K:p7RODA_LOC!#yK?;bv_unsigned!tMvHI!#uG78eq_ind_rK!#^}:2!#_?75False00!#qgb7S!zt$A7A_SHGOT!svpVARC4!#E%%5Lists4List2In!#[$<prod!#x8=!sF%1!#qew;ib_shz_rngs!u~k9!~t%_of!#Tf<of_nat!t@k4nshz!yd<!#o9<!#_B$1I!ww'9micromega:ZM!s1';!u2%!tm$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKi!#bP>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#tx<!v>%!t8J5!t8E3!wo<8B!uq&C!z@@CZ!sT$Checker_sound!{T9eq!{T?bool01!t:A=!t:0C!{6<4fi!tS:3and01!#>R_>cell!s<%_out!w%E7!#@gr_savedC8!#CYTPropExec4getr!#\HsR0!#=h@7Z_to_bv!tGp9ib_fslots!#=f77f_equal!sC86!#>'$!#65?1!s`89False_!y}5!#7f22K!{8@!#7f/2!~4D5Psatz06!sOK!tLO1!u}@3!#6LE!#5/E4!#P:r6STORED!s}s4TYPE!#ZDsBAD!#`a<opp!w&F6!#?}j3SHB!#@qkshz!#Fxk3shz!#3$pIB_LENFIX!#URpIB_DIST!s~s8IB_ORDER!#<49x!#NLd3D6A8!w5%E1:shz0!sL%!#6@8and_ind!#6@8or!sB$!t_o9shz!t^&!vvjLib6a?!#Ip'_rang!t'i6IbRt6a?!#U&'!u/n!t&&=!sK$win_grow!#N#w8!$EP&!{/p6bm_ctx!$Bhzmem_gen4!t-x7!v0%g!#eer=i!s3%_state00!#;Usir_put!w:~_gen!#JS69SatDivModCZ_mod_nonneg!s,&!#;=;>pow_pos!sN&!#YR74True!$:i=:pow!t6'!|,xsf!~5&!}3zmem_sf!}3tpu!$4urm_zs".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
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
  (* r5: the frame without left's slot [FA + 392, FA + 408): IBMEM reads no byte of it (the arms store left there) *)
  Definition ib_rd (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 392) \/ (FA + 400 <= a /\ a + n <= sp)) \/ (NF + 32 <= a /\ a + n <= NF + 40)
    \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (CP <= a /\ a + n <= CP + 48) \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrA.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (* the same without `next`'s slot (its disjunct is False, so the others keep their places) *)
  Definition ib_rd_nx (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 392) \/ (FA + 400 <= a /\ a + n <= sp)) \/ False \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (CP <= a /\ a + n <= CP + 48) \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrA.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (* the same without the ctx's in_n and served cells either (CP + 8 .. CP + 16): in() writes served *)
  Definition ib_rd_g (a n : Z) : Prop :=
    ((FA <= a /\ a + n <= FA + 392) \/ (FA + 400 <= a /\ a + n <= sp)) \/ False \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ ((CP <= a /\ a + n <= CP + 8) \/ (CP + 16 <= a /\ a + n <= CP + 48))
    \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrA.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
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
     put's slot is [FA + 296, FA + 304) (IbCtx6a's bm_put); at 1.3.1 it was [FA + 288, FA + 296) *)
  Definition ib_rd_sw (a n : Z) : Prop :=
    (((FA <= a /\ a + n <= FA + 296) \/ (FA + 304 <= a /\ a + n <= FA + 392)) \/ (FA + 400 <= a /\ a + n <= sp))
    \/ False \/ (ZP + 56 <= a /\ a + n <= ZP + 64)
    \/ False \/ ((CP <= a /\ a + n <= CP + 8) \/ (CP + 16 <= a /\ a + n <= CP + 48))
    \/ False
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrA.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (* r5b: ib_rd_sw without out()'s ctx cells [CP + 16, CP + 48) either (the CP disjunct's second half is False) *)
  Definition ib_rd_swo (a n : Z) : Prop :=
    (((FA <= a /\ a + n <= FA + 296) \/ (FA + 304 <= a /\ a + n <= FA + 392)) \/ (FA + 400 <= a /\ a + n <= sp))
    \/ False \/ (ZP + 56 <= a /\ a + n <= ZP + 64)
    \/ False \/ ((CP <= a /\ a + n <= CP + 8) \/ False)
    \/ False
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrA.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) ib_shz_rngs /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  (** r5b, the most general core: ibmem_gen3 for a new out() state o' too, with its ctx cells (out()'s run) *)
  Lemma ibmem_gen4 : forall (b : ibst) (w' : iw) (i' : ZArmsGen.ib_inst) (o' : ZArmsGen.ib_outst) (I0 I0' : Z)
                            (M M' : word -> option byte) (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_swo a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    ib_sfields (w_s w') M' -> (exists p0, cell s6a_segs M' (FA + 296) 8 p0) ->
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
    ltac2:(KReplay.run1z (kr_t_IbMem6a ()) [] "#=>Np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000g001Bg002WS10g003cS11g0052S12Q12g005PS13g0063S14g006QS15Q!s%1g0076S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g007[Q13Q14Q18!sY%>O1S1?pB1000S1@Q1@g008=g009Bp,1vO1g00:WS1Ap,1vf9f5f3O4g00;lf2f4f3O3Q!t$$=3S!uG$=LS1CQ1?f6f0!sc$=fS1DQ!t7%EO3O1Q1BQ!sI'1O1Q!s<%!tQ%i201xpB1120g00>HS1Fg00?KS1Gf5O2Q!v:'@_f1f0O2g00B>S1Hf8f2f1O3!sl'11n!sl$1i221a!s1$2g00CHS1IQ1Gf7g00DXS1J!uZ+ElS1K!uP$GAg00HaS1Lf>O1f8!t4$J5S1M!tM+JOS1NQ1Gf:g00KQS1Og00Kng00MAS1P!s{%O1S1Qg00NTS1R!wx/O2S1S!s4$SQ!wz%TO1S1UO1!s[%V!s,%WO2S1Xg00OWS1YQ!s%7g00P6S1Z!sW%[O1S1\O1S1]!sq%O1S1^f0O5i232p0pB0123O2Q!u2&Q!u,$PUS1_!u$%Q1RQ!yL%`O2S1aQ1^Q1Of<g00QhS1bg00S@S1cf@!t+$2O5g00TTS1dQ1Gf;Q1Of=Q1bQ1cfA!sH%!sx$6O1!t}$Z!w/$UWS1e!sI+!vn%VoS1f!s1%XAS1gg00YZS1hfB!sJ%O!s|&!s5$S1if0O2O3i241j!uK$4O7g00ZnS1jg00[IS1kg00[eS1lQ!t;%!s`&m!x;$\CS1n!zB$2Q1mQ1lO3Q1nQ1jQ!s^$\]S1o!v0'Of>Q1iO2S1pO2Q1k!t[$pQ1mO2S1q!s4$o!y[+^1S1r!xl&2S1sO2O2!s}+_DS1t!s}'!ss'!sh%t!sh+`XS1u!sh,vO2!s$'!w|&=!w|%alS1w!w|-!~T$xO2S1yQ1]g00c?S1z!vq%dQS1{g00dnS1|g00eNS1}Q12O1fBO3O2O5!t&&>!t[$!s}/5!ze'!#3h%~O1S20O1S21O2S22Q1]Q1|!t5%enS23!s4$!t'&CO3!xn,ln010!s#$20000O5!wF$|Q!sY1DO3g00fKS24O3!vX$!wk%z!s+${!sQ/EO3S2!~r$!vN'3Q!zG%@!vo+!z=3!sR+Q!z,'fkS26Q25!{5$7O2!#3G$Q!~J'!v7&A!w;%hAS27!v<3!v,%8O1S29O1S2:O2S2;Q!}/'52ma!zb$5O!st/!w,1!s_$<O2S2=Q1^g00iTS2>fEO1!wb+B!s[3!tA%?O2S2@!s[%jbS2AfF!s[-C!s[1`O2S2B!y6%l0S2CfG!sS-D!xl:!xo%5!xr'2DO1S2EO1S2FO1S2GO1S2HO2S2I!tU%m@S2JfHO1!~}$nJp,1vfC!{o'!t3$O!t,1!s%A!#6%'!s%$!um%K!#57&!s$?S2Lg00o]S2MO2!ut$Q!#7B'2S2NQ1jg0112S2O!s?+g011NS2P!to'!uj&Q!s6$S!s%1!sB&RO1S2SO1S2TO1S2U!t+%VO2S2W!{%+g011kS2X!t7+Q2<O2Q1lO3S2Y!v6$!s?+PQ!t>2!w9%ZO1S2[O1S2\!t1%]O2S2^O2S2_O2S2!uV$jQ2NQ2`Q!#=F$g012KS2aQ10Q11fMfLfKO5fIfGO4f0!sQ'jQ2WQ2_!sZ&Q!sU+QfPfOO5fMfK!sU%!sL%jQ2YQ2^!sU4UfTfSO5fQfO!sU%YQ2^g013\!xp$P!tm&OQ1lQ!|U'O2S2b!s='OQ!|l5!s%%!w&%c!w6%dO1S2eO1S2fO2S2gQ!w2%h!#32%2X!sm-x!w&+iO2S2j!tR&bQ2j!u64ZfYfXO5fVfT!u6%!sL%jQ2hQ2i!sU4^f]f\O5fZfX!sU%hQ2ig014o!ue$Y!ue-g016AS2k!uj,l!uj-kp!}$<5Q!u_%m!{=1nO2S2o!un&p!un-k!yr5qO2S2r!t[&lQ2r!u?4cfbfaO5f_f]!u?%!sL%jQ2pQ2q!sU4gfffeO5fcfa!sU%pQ2qg017S!un$b!xU/!#3T&O2S2s!ui,!#3k'!#6'$t!u@&u!u@,!#45+!x0,vO2S2w!t,&sQ2w!ti4lfkfjO5fhff!ti%!sL%jQ2uQ2v!sU4pfofnO5flfj!sU%uQ2vg018f!u@$k!x01:8S2x!uE,y!x0-!s=&g01;JS2z!sK,{!uP&|!{`-!sE-}Q2O!s7+!~V,!#3N$~O2S30O2S31O2S32O2S33!ta&yQ33!uE4uftfsO5fqfo!uE%!sL%jQ2|Q32!sU4yfxfwO5fufs!sU%|Q32g01<]!ut$t!x60t!u'+34!s='v!uS%35Q!#8#%l!#<y+2S36!sK$!#<^&!u@%7O2S38O2S39!t,%34Q39!ti4~f}f|O5fzfx!ti$!sL&jQ35Q38!sU3p+01Cp+01Bp+01AO5f~f|!s^%5Q38g01>1!uI$}O2!ty-o!ty,:!uI's!uI&;!sN$!sQ+!#CY+3<!sN$r!uL0=O2S3>!vI'!sS-?!s:'!t:+!#N#%3@O2S3AO2S3B!v#&:Q3B!uP7Hp+01Gp+01FO5p+01D!ua$!uV%!s[%jQ3;Q3A!sd7Lp+01Kp+01J!sd%!su$F!sd%!s[%jQ3>Q3@!sd7Pp+01Op+01N!sd%!su$J!sd%>Q3@g01?Ep,1v!t5$!v}+2LQ!#Jq&O2S3CQ!#>8+!s=&g01@XS3DO2S3EQ2]O2S3F!~]-!#KW'`!~]'3GO2S3H!vL&CQ3H!u$7Up+01Tp+01S!u$%Q!u9$!u$%!s[%jQ3FQ3G!sd7Yp+01Xp+01W!sd%!su$S!sd%FQ3Gg01Al!#?'+1!y=+g01CFS3IQ3I!#=_,MO2S3JQ2~O2Q1QO!#Ih$QQ3JO!~+$K!ug-Q!ua/L!u\&KQ3L!tv7^p+01]p+01\!tv%Z!u/$!tv%!s[%j!#C[$p+01[!#9\0xO2S3MQ1]g01CcS3NQ!xE%aO1O1S3OO5!sd>2!x?$P!sd%E;S3Q!sd/!sa@!#:}+UO1S3RO1S3SO1S3TO2S3U!sy%FSS3V!syVSQ1TO1S3WO1S3XO1S3Y!z:%Z!s~%GlS3[!s~V5Q2ZO1S3\!v;%]!s{%^Q1^!#8D'!sp&d!sp+!s?'!#KC3!#88'!#KC%1IES3_!td02O7Q!#Da&Q3Og01J_S3`!#Lz%!t|'\!t|=!vp$aO1S3bO1S3cO1S3dO2S3eQ1^g01L3S3fp!#DI$MKS3g!tM&b!tM&5!t7E;O1S3hO1S3iO2S3jQ1^Q!sz+NfS3k!szU!x4+8O1S3lO1S3m!w9%nO1S3oO2S3p!x9%PBS3q!t00!t-ISQ!s~%r!s~%s!x9%t!s{%Q]S3u!s{32Q1Cg01S9S3vQ!vH+cO1O1g01TSS3wf0!#Q-+p+01^!#CXB!#IF$EO1S3xO1!s$02S3y!sY$7O1S3zQ1]!{G1!u=+!zK$O1S3{!sb'S3|!yk+UmS3}!tz&d!t#%O7!#^V&61opB1126!#VT&!s?%g01WFS3~p,1v!zN,!{5$O3!#W%+O2!#4<6b!sU$p+01`!#4<$^!wM$O4p+01R!w_,]Q3MQ1]Q!#3x'c!x+6^Q3P!sK$Q!u90!sK4U!sK$V!sKAZ!sK$[!sKA!~'?^!~'KQ!}~+!w9+!}~-N!sB/Q!~,4_Q!}T$!|S&!z$,e!sq&5!sT3!}%-Q!||+!sT<p!u|$q!sM0!sK4t!sK$u!sK32Q1CQ!{d/f!z,$40Q!{b5aQ3yQ!zv%!zM'Q!zH+g!zH1!zC7Q!z>0d!z>%^!z>3!u,1!yB1!uR:!yB1!sK:!yB1!sK:!yB?_!yBUe!yB>e!yB9`!yB140!x`4`!y6:f!y68`!y63f!up6`!y63f!y6<!xV$!y36b!y3?h!y3Se!y3%_!y3/!#4I6f!sS$p!ye$5p!#4Z&`O4f0!uT,a!y]3g!uy6b!y]3h!sK9!y]1!sK:!y]?b!y]Uh!y]>h!y]9c!#3y9i!y;8c!yi:!sT<!yi1i!u|6c!yi3i!yi<jO1O1S4!yl7e!yl?k!ylSh!yl%b!yl1!u'1!xs1!uP:!xs1!sK:!xs?c!xsUi!xs>i!xs9d!#3R1!x95d!xg:j!xg8d!xg3j!up6d!xg3j!xg<!x/$!xd6f!xd?l!xdSi!xd%c!xd,!#3P6j!sQ$p!y<$5p!#3a&d!#3P0e!y63k!uw6f!y63l!sK9!y6?f!y6Ul!y6>l!y69g!#3'9m!xl8g!yB:!sT<!yB1m!u|6g!yB3m!yB<nO1O1S42!yE6i!yE?o!yESl!yE%f!yE/!u%1!xL1!uN:!xL?g!xLUm!xL>m!xL9h!~\22!wj4h!x@:n!x@8h!x@3n!up6h!x@3n!x@<!w`$!x=6j!x=>20!x=Sm!x=%g!x='!~Z7n!sO$p!xk$!~Z$!~k$h!~Z1i!xg3o!uu6j!xgAj!xgT!ug,!xg5!sB%!xg5k!~5921!xE8k!xs9!sT=!xs0!sM&!sK4!xs0!sK,!xs322O!~5$3!xv6m!xv?3!xvR20!xv%j!xv,!u#1!w}?k!w}U1!w}>1!w}9l!}f23!wC4l!wq:2!wq8l!wq32!wq6l!wq32!wq<3!}f:n!wn?4!wnS1!wn%k!wn%!}d622!sM$!xB%!}d$!}u$l!}d1m!x@An!x@U4!x@>4!x@9o!}?:5!wv8o!xL:!sT<!xL15!xL6o!xL35!xL<!$$z$44!xO521!xO?7!xOS4!xO%n!xO'!w\-o!w\U5!w\>5!w\820!|v24!vz320!wP:6!wP720!wP36!wP520!wP36!wP<7!|v922!wM?8!wMS5!wM%oO3!|t96!sK$!ww%!s,$!},$0!|t%!y0,!wwT7!ww>8!ww93!|U:9!wU83!x':!sT<!x'19!x'63!x'39!x'<:!|U%5!x-65!x-?;!x-S8!x-$22!x-%!vi49!vi94!{b25!v/44!v]::!v]84!v]3:!v]64!v]3:!v]<;!{b:6!vZ?<!vZS9!vZ%3O3!{`7:!sI$p!w&$!{`$!{q$4!{`%!w+1;!w+96!zo:<!vb86!w8:!sT<!w81<!w866!w83<!w8<=!w8:8!w8?>!w8S<!w8%6!w8+!sl$p!w4'!$'y6!sE%=!sd%5!sQ,O4p+024g01XZS4!wb$TO1!ur,U!#nD-g01Z2S47!s|,[O3!v&'!sX'V!#aV-Q!sS/\!sS5W!#UY-!sS0]!sS5X!#JR-!sS0^!sS5Y!#@A5!wT'Z!#6gP!t90`O!#GS'!sw,[Q1O!u'$!$MO$!sW0aO3O1S48O!$N^5Q1eQ48O1!y`$!t?$1gQ1h!sf0bO3S4!#4/$!$NW&Q!s6%S4:!$NX$!$NS&!ut,\Q!$P]&!v=$Q4:!{a%!$H6/!sA%1X!$Gc%!$Qf+!$1@'e!uC3d!uC%;O1S4<O2Q!$O>'4<!$O>0Q!$O9,!vU$Q1bQ4;O1O2S4=O!$OA&4=Q4<O2S4>Q!$N}-!$Jp+!sR'4>Q!$N\0!}V-_!$:^,^!$6;+5!sK3yQ1]!$LJ6g01[AS4?!u],eO3S4@O!#JR32_Q!$NC,!$Mc0Q4@O!$N?@!sn1=!z\$>g01\PS4A!tK2B!u762@!sY$AQ!sD9BQ1]Q2C!sD+!sA-I!s_$J!sA&!ve,O2!x,$!$O}1Q!v%/fO3O3Q!$P-C!sZ0gO3O3S4CO!$P<4p+02a!$P?JQ26Q4C!|{%!$P:+j!{,6bQ!$Oj'!$Od0!t>&!$Fj02dO1S4DO2S4E!v8$!$DY&5!v/&!#:3%!{a0h!~W%!#:>4!#m36!s`0i!|C%F!#9v5!#mA4!sM;!#:E&4F!xj4!#m3,!sD'!#:7/!t[0jO!#Q092!#m4;!sf0kO!#V'Eg01]_S4G!#::&cO2g01_4S4H!s9'd!s9$`JS4I!tK%1Q!$7t/1QO2S4JO3Q!sG%f!$:D+3D!s<+g!xF,2f!s<+h!$6@,n!s<+i!#8D+!$DD'!sB'j!$GK/!s<'k!t`$!$c;%Q1KO2S4KQ1KO3!#<~+!v;/32O3!#=1$lO3g01aNS4Lp+02mO1Q1F!w-&nO2!$Ri$beS4Mp+02o!th8!$D=+!$Cm+4NQ!sY$30!|R-!|q+!#>j&?!sK,!#7+'r!sK1O2O2S4Og01d;p!#>j135p+034p+033O5S4Pp+03!uM$oQ1=!#7H$g01ePg01feS4QQ1<f0O2S4RO2Q2OQ4Rg01gOO2!xR$hdQ1?!v<$!$hN$?!|q$?f0Q1E!#:Z%6fM!$h/$!t8$f!#W\$2mf!zp%Q!t0%!uv$S!#39&g01iBS4TQ1n!#9k,QQ4S!#9S+!sS+O2S4UQ1X!#9X-OQ1!$UM$5Q15Q3YO1S4!$g1$4WO2S4X!sq+4U!sT315Q!$Xb+S4YO2S4Z!#:8,k!sW6!$3T$20O1S4[O1S4!$;'$4]!s,%^O2S4_!tB0!$Y3'!s~%ng01i\S4`!uf,4E!ts2!$U$/;O1S4aO2S4b!x]%cQ1nQ!sf&!vQ+!{^'!so/y!t@$4`O2S4d!s[-!#=21!sX-v!t0%e!#>?5!sM/s!sM%f!sM-l!sG/2L!sG%g!sG'!#?C$Sg01j9S4hO3!#9y&!#9/&xO3S4i!v>$!sW2kIS4jO3Q!sD+!#9+'!s/+jg01lYS4kg01m0S4l!s?%O2S4mg01mPS4n!s9%!z]$4S4og01n0S4pO3S4q!}Z+!{e%r!tP-!zq$3!{g$oQS4sf1!~3%!u4/g020cS4tg021CS4u!{j%O1S4v!#e/&i273len!|4$7O2i281P!s3$8O!#Q_,4SQ4sQ1aO1S4w!vB5!{k&!#q9'S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2Q4TQ4`Q50!s/$cQ4~!s8&4}!s/$dQ4|!s8'{!s/$eQ4z!s/$fQ4yg022PS51Q4gQ4xQ12g022jS52g023JS53O1Q1}Q53!v$$46S54!w0$O2S55g024TS56!#C$%252S57g025VS58!s;'6AS59g026`S5:Q5:g027@S5;g027`S5<Q!sQ&Q59Q!sG$Q!sB$8DS5=!sB;hS5>!tz%9SS5?!vg'5!s%<3hO1S5@O1S5A!~&$5B!~y'!s5%CO2g02:6S5Dg02:]S5E!s|$6O2S5FO4g02;@S5GO7Q!te9Q!t`$Q5Fg02;`S5HQ!tfG!s%,!$c_&4[O1S5I!td%J!ts/!s$1S5KO2O4Q5GO7O7Q1DQ5:O1Q!vn9!u&B!tw%lO2S5LQ5DQ5F!t#&S5M!sa@g02<GS5N!up%!uh-6O1O2O3S5O!sv$!s>$2LO2S5P!u&+O8g02<j!t+,;O2S5Qg02=Lf0f2g02>>S5RQ1|g02>XS5S!#D%%|g02?8f0f2O2Q5SO3dg02?d!u<%f1O3O4S5Ti294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!}p$<!sr$jQ1kQ5Cf0O2Q2Of0Q!w:$!#N;+!{m%U!#9B$f!}{,2S5V!#5}%!#B^,<f0!#3y%2O2S5Wf1O2i2=7__arith!tT$=O3!s$3Q4S!v}$2Q!}C/Q55Q!}/&!xbYF!xW2X!sVEHQ5O!z0,5QQ5T!vz%!vn%!ve%!v]2f0f0O2S5Y!v_%1!s'$!y7+!v?%!v9%5WO1!uz&5O2O6i2>2Hx!su$>!s+$0Q!#XJ$oO1e!s1-p+01B!#H7+o!#X[-!#D#'Q4PO3S5ZO1S5!|o$\O5ef}!s]0!#X`&5[O1O5efy!sD0!#XQ&!sD'u!sD0!#XB&!sD'q!sD0!#X31efm!#IH+!#lpO!t,$2O7ep+02c!sk/1Op+031!#Vz%!u_%!$TI$5^!t#41eQ5]O1S5_!wn$!#W{5!#EA/6!#EF+O5S5`O3S5aO!#X;/!s6%!#X80!ts$d!v#/!#X>$5^O5!sB$e!#P3430!#X:4!sR$b!#?q+5_O!#W{,5_!#W{:5^O!#E<&5^!s\$S5b!#Wi9!sR'5b!#Wi/e!sN$!tj-!#Wj7S5c!sN3!#Wm:!#T1-36O3S5d!#Wh430!#Wh=5d!#WhK30!#Wh'Q!#Wc,!tF%e!#QY230!#Wc+!sD9!#Wc&!sD'!sA-!#Wc&!sA%!v_,Q1jQ!v<M!y~$!v-Q!sY&!v0U!{5%!uz=!sF<!u|&!sF-!u~5!sC+!v$,O2f@!sQ,2!#^ME33!y^J9O3S5f!vV63!y^?f!vTM3!y^9!tF$g!u,6!y^,!sD8!y^+g!v^13!y^-g!v\1g02@CS5h!v;0!v``p+038!vR%S5i!vUK!s\&!vW>S5j!vZ:p+037!#36$k!vO:!sI-l!vT:!sI-m!vY7!sF-nO2S5oO2S5pO2S5qO2S5r!vj%^S5s!zI'p!#VG'!vq8p+02op+02!$zZ+Q4tQ1^O1S5tQ!#U44!${$+!#6|%!s]+5tO2S5u!#U;04X!sX25uQ!#TW14_!sI5!#T$3Q!#S{1!s{5!#Sh$5v!#Sh>!t65y!s\%w!#Sq$5x!#Sq;!sa5v!ti'1!#:80!sP5s!sP2l!sJ5!#D~$!#SI/!wV,!#S{+5t!#Sv$5y!sS<jO3Q!sE+!#Sw5Q!#S;$!#S1-!sc,!#S'05tQ4vO3S5z!wN%!#Rb&!#R]4!sh,w!tz0!#RV&S5{!~M,!s$%S5|O2S5}O2S5~O2S6!#RM+60Q4TQ5vQ5!#RM&5}Q51Q5xQ5|!s/$w!wk$!#G^W!#G1B!#L]1xO2S61O3S62Q5DQ62!#GJP5!%4Y$Of0!sq&3Q63O!#G@-!xy+!#GF%Q5we!#JB1!u_B7!#J?ULQ5H!#J?,64!#Pr+MO8!uQAS65Q12Q4rQ5U!#Lp-S66!uF-p+02<O2!uK&!u9v!wo12:O2S67O3Q5Hg02AjS68!sG$!sD%QO2S69Q14Q2U!zO$6:!ur&!uo,!t<?!xl&!sy$69Q1<O3S6;!xz'8!xzE2O!xt%2:O2Q2V!~W%!#Pf$xO2!%/2%4aO2S6<!#Pg3!vr/8!vr,kQ5uQ6<O2ef1O<Q5hQ5iQ5r!#HL$5hQ5jQ5q!#Hv$5hQ5kQ5pp+02a!s4$lQ5op+02`!s4$mQ5np+02_p+02^O4!s$,i2?2_H!u?$?i2@2C!%M,$@!#^i$n201100001012!#;r%!#:z-2o!#6|,!#xi;o!#ABE!#OK$6=!#xb5o!#A@=6=O3S6>!#ACI2o!#AC4!tG&?!u+6!#AA'!sD9!#AA&!sD'!sA-!#AA&!sA%!#5n-e!wM$!#XX$Q6>!#xGMQ5`O3O3S6@O!#xE7!#nq/!#PC2!#xE36@O!#xE/!#MD$!#O931!#xF4S6A!sF,0Q!#x02S6BQ1jQ6AQ6BO2f>!s{63!#yC=33!sx6CQ5h!sn64!sn66Cp+02bQ!#AY7!t$1p!#AS+4EQ!#AE74E!~$'!sI%O2S6D!#A93!sL'6D!#A35!sC-!#A,C!so/!#A#$6E!#A#>!t&/!#mi+!#@s;!sU/!#@m:!sJ/!#@g4!sD-!#@a54E!#@[$!#@M34E!#@GW4E!#@A+!#@3D4E!#@,$!#?r4!vh%FO2S6G!#?l+GQ51Q6EQ6FQ!#`1u!#:]04DO2S6HO3S6IQ5DQ6I!#:=&!slF6IQ!#@1$JQ5D!t$4aO2S6KO3S6L!#`nR!#:Q$!tj%MQ6MO!{R'6M!%E?%!sF$!t0$NO!#@d-!%Kv'!#@d&6Ee!#@^`!#@1-!#@iB!v^-!#=2F4r!z|&1Of1!ue&O!#<s3!uI'p+02N!#@g~!#@g1fO2S6PO3Q5HQ!#@DR!y#$!#@6Xf!#@6/Q6O!x`%!#@+5!v7/J!#@+-6D!#@+%0O<O4i2A3C56!t9$A!#?6$!#?&'0!#?&7!#av5!$3'=o!#8f3O2efi!#KT&\!$2V330!$2V65aO1S6QO1!#]?5!$2I2!sM;!$2I&!sF$!sD4!$2I&!sD'!$2I8!#e{/7p!#f$'O5!$2^:32!$2^C!s{08!t$,!s{'!$2s@!#>A$!wY$4kQ4mQ4og02BMO3S6R!#=7-1OQ3Jf1O2S6SQ1^!#p#$g02CcS6Tg02DdS6U!wl%g02F7S6VQ14!%ZU$6Wf!#78'XO5!t\/i2B1r!s1$B!tU5F]!xe&3S6Y!t[21Qf!sv$ZQ1^f1!s{'i2C1c!su$C!t-%Q!$5F'30O2f!#5^$2Q!uR/5Q!uH%!ti3!td0!tN/6Q!tD2!t?/S6[Q5h!t566!t5A6[!sZ+f4f!$%Q$3!sd,7!sd-Q1nQ1C!vD$!$&#%!$#|/!#z@,!%>#$!#yv%6\O4S6]!s[+f3f2O4S6^!#kS%!sx2x!ss,3sO1S6_!sl%`O4S6aQ!s];R!%E\$6b!tZ4!%Z_,S6cO4S6d!sl?UO1S6e!tS-nO1S6!%6z$6gO4S6h!se>3WO1S6i!tS31S!%h7$6j!t[/kO4S6l!st>2FO1S6m!st15Q!sl'S6!$wa$6oO4S6p!te?xO1S6q!te4:!t]/rO4S6s!sl?\O1S6tQ1RQ5AO1S6uO4S6v!u7?[O1S6w!tF02U!tA,xO4S6y!sg;2?!up32!xR$z!sc%{!s,%|O4S6}!tS>4!tS$~!y/4a!us-70O4S71!y/?!vP%~O1S72O1S73O1S74!y?-c!sr'5O4S76!sr?SQ!sj%7O1S78!yD62cO1S79!tp/:O4S7;!s|%4`!#EN6O!#J'+7:f3O2Q1kf3Q6\O2O2f1!tW&!}A/4f3O4S7<O3g02H4S7=Q4mQ12!u#$!$5W%Q12f0f0i2D1pi2E1zn200112D00012012E12Ei2F1epB012FS7>!t205f4O4S7?f0O6!#<0%6\f4O3Q!t<=1!t27!t,'@!t,06f!w5$Af1!t,+1!#4D$f6O!$5T1f7!s8+6\f7!ul%QS7B!s8%!sP$!v]'0!v]%0!v]&!tK$6S7C!#C&2g02HmS7D!#Ao%!#I>^?Q12Q7:O2S7E!$/5+6\O2S7!#_F'7G!slA7FQ5DQ!sV+!#Ho<!ua+!t0&HQ1kQ6\!yE'0!#B[$f8f0O6i2G1!#ZW$G!#BM%0!#H]%G!s0,i2H3Hi!$:=$Hf0O1!{c,6aQ7<!{t/6d!s73h!s73l!s73p!s73s!s73v!s73y!s73}!s7271!s736!s73;!s7%!}%?!u]/?!u]3?!u]3?!u]3?!u]3?!u]3?!u]3?!u]3?!u]3?!u]3?!u]3?!u]3?!u]>!|#,5!|#%5!y?+!us-A!~4/7>Q6a!}_,7f6O4S7I!~f/`!}Z$!sX,@!sX08f7O4S7J!~9/xf8O!~4+xf9!s3+6`!s3$!~&&`Q!}`5Q!}[g!}P0`O2S7K!#SeG7K!}MU`!#XO%`!}J3:f0O6!}EC!}>8d!wj%!zN0A!zN3A!zN3A!zN3A!zN3A!zN3A!zN3A!zN3A!zN3A!zN3A!zN@!uJ/I!uJ3I!uJ3I!uJ3I!uJ3I!uJ3I!uJ3I!uJ3I!uJ3I!uJ3I!uJ3I!uJ<!|p,7!|p%7!|p4dQ7J!|p3d!|>,9f8O4S7L!|p/c!|>$!|p0!sX-:f9O4S7M!|p-6bf:O!|c+bf;!s3,c!s3$!|p&c!|p~!|p,cO2S7N!|pIN!|pUc!|p&c!|p3<!|p\h!wj%!z;0J!z;3J!z;3J!z;3J!z;3J!z;3J!z;3J!z;3J!z;3J!z;>!u7/L!u73L!u73L!u73L!u73L!u73L!u73L!u73L!u73L!u73L!u7:!|J,9!|J%9!|J4hQ7M!|J3h!{p,;f:O4S7O!|J/g!{p$!|J0!sX-<f;O4S7P!|J/ef<O!|=+ef=!s3,g!s3$!|J&g!|J~!|J,gO2S7Q!|JIQ!|JUg!|J&g!|J3>!|J\l!wj%!z$0M!z$3M!z$3M!z$3M!z$3M!z$3M!z$3M!z$3M!z$<!t|/O!t|3O!t|3O!t|3O!t|3O!t|3O!t|3O!t|3O!t|3O!t|8!{|,;!{|%;!{|4lQ7P!{|3l!{J,=f<O4S7R!{|/k!{J$!{|0!sX->f=O4S7S!{|/if>O!{o+if?!s3,k!s3$!{|&k!{|~!{|,kO2S7T!{|IT!{|Uk!{|&k!{|3@!{|\p!wj%!ym0P!ym3P!ym3P!ym3P!ym3P!ym3P!ym3P!ym:!ti/R!ti3R!ti3R!ti3R!ti3R!ti3R!ti3R!ti3R!ti6!{V,!$~g$f=!{V4pQ7S!{V3p!z|,?f>O4S7U!{V/o!z|$!{V0!sX-@f?O4S7V!{V/mf@!{I,mfA!s3,o!s3$!{V&o!{V~!{V,oO2S7W!{VIW!{VUo!{V&o!{V3B!{V\s!wj%!yZ0S!yZ3S!yZ3S!yZ3S!yZ3S!yZ3S!yZ8!tV/U!tV3U!tV3U!tV3U!tV3U!tV3U!tV3U!tV4!{0,?!{0%?!{04sQ7V!{03s!zV,Af@O4S7X!{0/r!zV$!{00!sX-BfAO4S7Y!{0/qfB!z{,q!&Ul$!sr'C!{0,r!{0~!{0,rO2S7Z!{0IZ!{0Ur!{0&r!{03D!{0\v!wj%!yG0V!yG3V!yG3V!yG3V!yG3V!yG6!tC/X!tC3X!tC3X!tC3X!tC3X!tC3X!tC2!zb,A!zb%A!zb4vQ7Y!zb3v!z0,CfBO4S7[!zb/u!z0$!zb0!sX-DfCO4S7\!zb/tfD!zU,tfE!s3,u!s3$!zb&u!zb~!zb,uO2S7]!zbI]!zbUu!zb&u!zb3F!zb\y!wj%!y40Y!y43Y!y43Y!y43Y!y44!t0/[!t03[!t03[!t03[!t03[!t00!z<,C!z<%C!z<4yQ7\!z<3y!yb,EfDO4S7^!z</x!yb$!z<0!sX-FfEO4S7_!z</wfF!z/,wfG!s3,x!s3$!z<&x!z<~!z<,xO2S7`!z<I`!z<Ux!z<&x!z<3H!z<\}!wj%!xy0\!xy3\!xy3\!xy2!su/^!su3^!su3^!su3!#vP-!yn,!$>}$fE!yn4}Q7_!yn3}!y<,GfFO4S7a!yn/|!y<$!yn0!sX-HfGO4S7b!yn-2?fH!ya+2?fI!yn,|!s3$!yn&|!yn~!yn,|O2S7c!ynIc!ynU|!yn&|!yn3J!yn[71!wj%!xf0_!xf3_!xf0!sb/a!sb3a!sb3a!sb+!yH,G!yH%G!yH371Q7b!yH271!xn,IfHO4S7d!yH-70!xn$!yH/!sX/JfIO4S7e!#48-~fJ!y;,~fK!s3+70!s3$!yH%70!yH~!yH+70O2S7f!yHIf!yHT7!#}3$Q70!yH3L!yH\6!wj%!xS0b!xS-!sO/d!sO3d!sO&!xz,I!xz%I!xz46Q7e!xz36!xH,KfJO4S7g!xz/5fJ!xz3!sX-LfKO4S7h!xz-74fL!xm,4fM!s3,5!s3$!xz&5!xz~!xz,5O2S7i!xzIi!xzU!#z-$Q75!xz3N!xz\;!wj%!x@%!s</g!s<$!xT,K!xT%K!xT4;Q7h!xT3;!wz,MfLO4S7j!xT/:!wz$!xT0!sX-NfMO4S7k!xT/8fN!xG,8fO!s3,:!s3$!xT&:!xT~5DQ7E!xI'7G!wwH:O2Q7H!wo-P!woR4`g02IKS7l!wP,L!wP%L!wP+!$1%%!sX$!$IM'002110!s3&!sF?1!sF31!sF~!sF~!sF~!sFd!x',2!x'%!$4Z$O2S7m!$^R+7p+039p+038Q1O!%U,0!$;=,3SO1S7nO1S7o!$;6$pO2S7qf3O2S7r!$Iq'Q6TQ!$Ig&Q6VQ6Wf4!#>@$S7sp!$_e&1Q7rQ5tQ5!~t%!$_L,7!#U}%1O!sI%O2S7t!$_L3!sL'7t!$_L'S7u!sF'_!sF/!$_O-S7v!#3x$!$_R1!su/b!#:,&!$_O:!t&/!$_OE!sU/!$_O:!sJ/!$_O4!sD-!$_O57r!$_O97r!$xpXOQ7qf5O2!$_VN7r!$_V>!vC%TQ7uQ7vp-0!tM'2g02IjS7wQ53g02JJS7xg02K6S7y!sD%K_S7!$i}$\O2S7{Q!s?$Q!s:&!$iG$O!s6+ZO2O3S7|O3g02LHS7}O!$ZQ'O3!$>O,M4S7~Q12Q!%L3$2O2S80f1!s5&3O2O4S81!$ZyC!#=O\!%Jr$!'/N%2S82!#=TG82!#=T2!$[a'!tpOg02MRS83!sB7f5O6S84!tVA5FQ5Dg02N6S85!s7$!uF%5!uF+6!#@&&pO2S87O3S88!u+6!$d{e^O2S89O3S8:Q!$d@'88Q82O3S8;!vvH!s[&;Q6!{T$DQ86!t{+O8!$_1Bi2I4__x!{|%Ii2J4__x!%A3$Ji2K4__p!%Jj$K!{a/Q7mQ1jf4Q1kf1Q3If!vK'<O!#5@+1Of!uY'=!#7C$f3!sM&>f4O2S8!#i5$Q1OQ8?Q1xO!z|%!$`E+!$VM&<!s+$I!s+$J!s+$Kf0Q1kQ3IQ7q!&w,+S8@f4!%fW-f1p+01PO6!#?2$Q7v!$f[%!uC,!}v$Q7x!}S1[O2Q7|O3S8AQ!}?1S8B!#A]+!}=$!}3$!#Ah%O4S8C!}1}!xI+Q!{g:4O6S8D!|jF!zdF!s+%PQ87O3!zo&1`O2S8EO3S8!%N80!$iiN!zo&!}2%F!t,%86O3S8G!zw'!zuD!zm%!zW4!#>q&1O2!#>u%Q!'?<$2L!z8$!u7&Hf!%7}&l!z;$<f3O2S8I!z9B!z3%f4Q6\O2!z#-!%gc$`O5!y|%!t^,!yA-!y+\8D!#6UA6!#6UR!#5sC!%+m,4Q2\!{\%J!xXQ!xR%G!#4C'!$lJ,!xJ[f2!#3u$!#D5$!s2%2]!#3I+I!$lg5!x5=Q7:f4!x56W!x5'!#@C%!%-5+!$c='!#EA$J!$XR$^Q7sO5ei2L2Ho!s`$Li2M2Fq!s2$M!#Fe$!s+$!#L3$!$eR+f3!$d@7!$e\&!#Pj+!#OM&Q1xQ!&y|@3xO1S8!'G&-2S8LO4S8M!$^E<g02NYS8NO4S8O!sM<H!tI9!$\4$S8P!t:%QO4S8R!sk<:!sk02fO2S8SO4S8T!sY;4D!ui?!%o@$!ua,UO4S8V!sr<ag02P0S8WO4S8X!sM;3TQ!%oF/`O2S8YO4S8Z!$`P@29O1S8[O1S8\!'5>+4S8]!$a0A5Q73!ve%^O1S8_Q4s!sf,1S8`O4S8!$hl;3dQ3tO4S8b!sH<i!vc92GO1S8cO1S8dO1S8eO2S8fO4S8g!sq<o!$bA%!s%>!$eZ+!s$/S8hO1S8iO4S8j!v/>7nO1S8k!u$08\O2S8lO4S8m!$eb>VO1S8n!x,02?O2S8oO4S8!$i:;8e!t<1_O2S8qO4S8r!x$A3]O1S8sO1S8t!%@o+4S8u!x`D!}\'S8vQ3jO4S8w!sZA!yo%!~?$yQ4sQ2;O1S8zO4S8{!v2?!tq$|Q2;O4S8}!t2B!z>$~O1S90Q4sQ3PO1S91O4S92!uHD15Q77O1S93O1S94O1S95O1S96Q3PO4S97!sh>2mO1S98!wM1nO2S99O4S9:!u,Bx!vh$9;Q!'2@;W!w4&9<O1O2S9=O4S9>!s}B!ut$?O1S9@!t$4V!sn%AO4S9B!sn>6{O1S9C!wx$!%,B'S9DO4S9E!s^>5@O1S9F!#490xO2S9GO4S9H!tA?fO1S9Ig02QES9JO4S9K!sU;4W!xV$^O1S9LO4S9M!v2A!v^$1S9NQ3^O4S9O!sU>7oO1S9PQ3ZO4S9Q!yWG2[!wn'RO1S9S!sC01!#;30!s5/7nO1!s$;S9TO4S9U!vP?_O1S9V!v%$ZO1S9WO4S9X!sX?nO1S9Y!xB,4S9!#8mA8d!t\%[!t5$UO1S9\O4S9]!v7G1SQ2F!uJ/^Q3UO4S9_!tCBs!sU%`g02RYS9aQ8W!t|%b!wVH!#<O'S9c!}T1kO2S9dO4S9e!spA!':+$S9f!un$MO1S9gO4S9h!z$BR!s]%iQ3MO4S9!#9&>8cO1S9kQ3yO4S9l!t#B5!t#%m!#7X-9n!v,G!%zp$!se%oQ3pO4S9p!wGB~!sU%q!#3H294!#3H$rO4S9s!xrJ!#>f$!tQ'tQ3eO4S9!#9d;4^!sg-!#=8'5!s+-!s%$!#dC$!s$7S9vO4S9w!tmK7!sa/!#F+08vO2S9!wg$z!wgB?!sf%{!#A{-9|!s[;!&<_,O4S9!#;%;2<!%61+4S9~!sN%!$KH4!s$s!tY$!#X`$xf4!#L$$4Q9PO2O2S:0!sE,4W!sE-;O!#gZ,^!s?-!#c'%S:1!$|e,8M!$sN$!#sY-8MQ!${^/8L!${^07@!sI$!$zz/x!$zu-xf7!#s-'1x!s+$!so'8!w$&!uM'1O2S:!#NR%9PO2S:3O2S:4!uS0!sK$5!sK&;O2S:6O2S:7!u\,!sH$8!sH&{O2S:9O2S::!ug%;!#O7&012!uK-7O3!#toBg02S6S:<!#Z,k61Q5DQ61!#`0G!sS%!#Y8$!v;%=!s^&S:>O7Q!tfn!#b6%WO2S:?!tq[!wa$@!tq+AO7!tZX89!tO[!xh$B!tO+CO7!#~+@!zG,!%H|%!s1$!w1%D!}7/4W!sG0!u_$E!|u-!sD0!tT$F!||%!#z+&!z:$?!%$E$!s2$Gf!#~uI8O!$~918R!s73T!s73V!s73X!s73Z!s73]!s73!%%R28b!s73g!s73j!s73m!s73!%%c28r!s73u!s73w!s73{!s73!%%t292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73!x939Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73!%-e29!x939!%-v29n!s73!xJ39!%//29!xJ39!xJ39z!s73|!s73!x[4~!s7%!#<}~!#<},!tB$8O!%,}18R!s73T!s73V!s73X!s73Z!s73]!s73!%1>28b!s73g!s73j!s73m!s73!%1O28r!s73u!s73w!s73{!s73!%1`292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73!x939Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73!%6Q29!x939!%6b29n!s73!xJ39!%6s29!xJ39!xJ39z!s73|!s73!x[4~!s7%!}I~!}I$!t@$!#Dw&6!#Ff$6!#GF%!sB,4W!sB-;O2O2S:G!#Dh+!sB,{!sB%HO!$;y-8O!%8M48OQ!%8>/8N!%8>38OQ!%8//2?!%8/,2?!%7z,2!#uv$!so':O3Q!#F-8N!s[$!$;wB!#F%s!#B8$2?O2S:!%eIH:IQ5DQ!#F%'!#E~p!#Es$!tXQ@!tX,!#Ee\!tAQ!#EZ&!#EWM2!$$c%2?!{%6!sD0!#OH0!sA0!$3O'!#EN1:!#ENUR!%:Z18T!s73V!s73X!s73Z!s73]!s73a!s73b!s73g!s73j!s73m!s73!%=s28r!s73u!s73w!s73{!s73!%>+292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73!%Bu29!x939!%C-29n!s73!xJ39!%C?29!xJ39!xJ39z!s73|!s73!x[4~!s7%!#:r~!#:r'!t@$8R!%BF18T!s73V!s73X!s73Z!s73]!s73a!s73b!s73g!s73j!s73m!s73!%E_28r!s73u!s73w!s73{!s73!%Ep292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73!%Ja29!x939!%Jr29n!s73!xJ39!%K'29!xJ39!xJ39z!s73|!s73!x[4~!s7%!}6~!#E$28!#DH$8!#E$6!sB,!#eE1!s?,!#<y,!u:&8R!%LW48RQ!%LH/8Q!%LH38RQ!%L9/2H!%L9,2H!%L+,2H!#Dz,Qf<!#Dz;Q!s[$!#Dz~!#Dz>HO2S:J!#B,HJ!#Dz~!#Dz$!tXP!#Dzh!tAP!#DzVH!#DA%H!#Dz7!sD-!#Dz2!sA-!#Dz:<!#DzUT!%Nu18V!s73X!s73Z!s73]!s73a!s73b!s73g!s73j!s73m!s73!%Q}28r!s73u!s73w!s73{!s73!%R6292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73!%W#29!x939!%W829n!s73!xJ39!%WI29!xJ39!xJ39z!s73|!s73!x[4~!s7%!#:Y~!#:Y%!t>$8T!%Va18V!s73X!s73Z!s73]!s73a!s73b!s73g!s73j!s73m!s73!%Yi28r!s73u!s73w!s73{!s73!%Yz292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73!%^k29!x939!%^|29n!s73!xJ39!%_529!xJ39!xJ39z!s73|!s73!x[4~!s7%!|{~!#DT0:!#Cw$:!#DT6!sB,!#DT1!s?,!#DT5T!%`a48TQ!%`R/8S!%`R38TQ!%`C/2:!%`C,2:!%`6,2:!#DT,Sf>!#DT;S!s[$!#DT~!#DT767!#~7H7!#DI~?!tXU!#DIg!tAQ!#DIV!z:%Q2!zp7!sD0!#DI2!sA-!#DI:>!#DIUV!%c,18X!s73Z!s73]!s73a!s73b!s73g!s73j!s73m!s73!%e|28r!s73u!s73w!s73{!s73!%f5292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73h!s73!x939!%k729n!s73!xJ39!%kH29!xJ39!xJ39z!s73|!s73!x[4~!s7%!#:;~!t<,8V!%jq18X!s73Z!s73]!s73a!s73b!s73g!s73j!s73m!s73!%mh28r!s73u!s73w!s73{!s73!%my292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73h!s73!x939!%r{29n!s73!xJ39!%s429!xJ39!xJ39z!s73|!s73!x[4~!s7%!|h}!t:$!#C{&<!#CF$<!#C{6!sB,!#C{1!s?,!#C{5V!%t`48VQ!%tQ/8U!%tQ38VQ!%tB/4D!%tB,4D!%t5,4D!#C{,Uf@!#C{;U!s[$!#C{~!#C{8H!#A-HH!#C{~!#C{$!tXP!#C{h!tAP!#C{U4D!#CB$4D!#C{6!sD/!#C{1!sA/!#C{:@!#C{UX!%w=18Z!s73]!s73a!s73b!s73g!s73j!s73m!s73!%y{28r!s73u!s73w!s73{!s73!%z4292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39!&#G29!xJ39!xJ39z!s73|!s73!x[4~!s7%!#:$~!t:'8X!&#%18Z!s73]!s73a!s73b!s73g!s73j!s73m!s73!&%g28r!s73u!s73w!s73{!s73!&%x292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73!x$39!x$39!x$39_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39!&/329!xJ39!xJ39z!s73|!s73!x[4~!s7%!|U{!t8$!#CU&>!#Bx$>!#CU6!sB,!#CU1!s?,!#CU5X!&0_48XQ!&0P/8W!&0P38XQ!&0A/4a!&0A,4a!&04,4a!#CU,WfB!#CU;W!s[$!#CU~!#CU8!&UUH6K!#CU~!#CU$!tXP!#CUh!tAP!#CUVa!#Bt%a!#CU7!sD-!#CU2!sA-!#CU:B!#CUUZ!&3M18]!s73a!s73b!s73g!s73j!s73m!s73p!s73r!s73u!s73w!s73{!s73!&63292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73!x$39!x$39_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39!&;F29!xJ39!xJ39z!s73|!s73!x[4~!s7%!#9m~!t8%8Z!&;918]!s73a!s73b!s73g!s73j!s73m!s73p!s73r!s73u!s73w!s73{!s73!&=w292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73!x$39!x$39_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39!&C229!xJ39!xJ39z!s73|!s73!x[4~!s7%!|By!t6$!#C/&@!#BR$@!#C/6!sB,!#C/1!s?,!#C/5Z!&D^48ZQ!&DO/8Y!&DO38ZQ!&D@/3T!&D@,3T!&D3,3T!#C/,YfD!#C/;Y!s[$!$B1~!$B1=3TO2S:!#@EH:!#C:~!#C:$!tXQ!$B1h!tAP!#C:U3T!#BY$3T!#C:6!sD/!#C:1!sA/!#C::D!#C:U]!&Gh18a!s73b!s73g!s73j!s73m!s73p!s73r!s73u!s73w!s73{!s73!&J=292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73!x$39_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#9e}!t6$8]!&OT18a!s73b!s73g!s73j!s73m!s73p!s73r!s73u!s73w!s73{!s73!&R%292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73!x$39_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!|/w!t4$!#Bl&B!#B7$B!#Bl6!sB,!#Bl1!s?,!#Bl5]!&Xh48]Q!&XY/!%GX&!&X_38]Q!&XP/8\!&XP,8\!&XC,8\!#Br+!su+F!#Bx:!sH+E!#B~~!#B~@8\O2S:L!#@1HL!#B~~!#B~$!tXP!#B~h!tAP!#B~U8\!#BE$8\!#B~6!sD/!#B~1!sA/!#B~:F!#B~Ua!&\=18b!s73g!s73j!s73m!s73p!s73r!s73u!s73w!s73{!s73!&^Y292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#9d{!t4$8a!&d%18b!s73g!s73j!s73m!s73p!s73r!s73u!s73w!s73{!s73!&fE292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!{tu!t2$!#BX&!$6T$f!$746!sB-!#BX1!s?,!#BX5a!&m+48aQ!&lu/8`!&lu38aQ!&lf/8_!&lf,8_!&lY,8_!#BR+8`fH!#^F;`!s[$!#BF~!#BF>_O2S:M!#?QHM!#BF~!#BF$!tXP!#BFh!tAP!#BFV_!#Ae%_!#BF7!sD-!#BF2!sA-!#BF:H!#BFUb!&pX18g!s73j!s73m!s73p!s73r!s73u!s73w!s73{!s73!&rc292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#9?y!t2$8b!&xD18g!s73j!s73m!s73p!s73r!s73u!s73w!s73{!s73!&zO292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73!x$39e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!{as!t0$!#Ax&F!#AC$F!#Ax6!sB,!#Ax1!s?,!#Ax5b!'%648bQ!'%#/3t!'%#38bQ!'$p/3d!'$p,3d!'$c,3d!#Ax+3tfJ!#Ax:3t!s[$!#y@~!#y@>dO2S:!'b9H:N!#Ax~!#Ax$!tXP!#Axh!tAP!#y@Vd!#A?$3d!#y@7!sD-!#y@2!sA-!#Ax:J!#AxUg!'+s18j!s73m!s73p!s73r!s73u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#9+w!t0$8g!'4_18j!s73m!s73p!s73r!s73u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!{Nq!t-$!#AR&!%NB$f!%Nz6!sB-!#AR1!s?,!#AR5g!'=@48gQ!'=1/8f!'=138gQ!'<z/3i!'<z,3i!'<m,3i!#AR+8ffL!#\L;f!s[$!#AR~!#AR>iO2S:O!#>]HO!#AR~!#AR$!tXP!#ARh!tAP!#ARVi!#@q%i!#AR7!sD-!#AR2!sA-!#AR:L!#ARUj!'A618m!s73p!s73r!s73u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#8qu!t-$8j!'Hz18m!s73p!s73r!s73u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73!x939l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!{;o!t+$!#A+&J!#@O$J!#A+6!sB,!#A+1!s?,!#A+5j!'QJ48jQ!'Q;/8i!'Q;38jQ!'Q+/3o!'Q+,3o!'Pw,3o!#A+,ifN!#A+;i!s[$!#A+~!#A+>oO2S:P!#>7HP!#A+~!#A+$!tXP!#A+h!tAP!#A+V!'~m%3o!#A+7!sD-!#A+2!sA-!#A+:N!#A+Um!{`%!s7,p!s73r!s73u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#8^s!t+$8m!']+$!s7,p!s73r!s73u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!{$m!t&$!#@^&!'`I'!#@^5!sB,!#@^1!s?,!#@^5m!'eT48mQ!'eE/8l!'eE38mQ!'e6/8k!'e6,8k!'e%,8k!#@^,lfP!#@^;l!s[$!$82~!$82>kO2S:!+O#H:Q!#@^~!#@^$!tXP!#@^h!tAP!$82V!+H}%8k!$827!sD-!$822!sA-!#@^:P!#@^Up!{`%!s7,r!s73u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#8Kq!t&$8pQ7j!t;/8r!s73u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73!xJ39s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!zmk!t$$!#@8&N!#?[$N!#@86!sB,!#@81!s?,!#@85pQ7k!#@82!+Ut,OfNO4S:!%iS/ofN!#@G2!sX-PfOO4S:!%ib-8nfPO!#@V'nfQ!#@V+!s\%!s~'R!#@V;o!s[$!#@V~!#@V>nO2S:!+_YH:T!#@V~!#@V$!tXP!#@Vh!tAP!#@VVn!#?u%n!#@V7!sD-!#@V2!sA-!#@V:R!#@VUr!{~%!s7,u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#8Vo!t$$8rQ:!%_h/8u!s73w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!zZi!s~$!#@0&P!#?S$P!#@06!sB,!#@01!s?,!#@05rQ:S!#@02r!#?V+QfPO4S:!%f-/qfP!#@02!sX-RfQO4S:!%f=-8ef!v?$!s3'S!#@0+eQ!#@0+qfT!#@0;q!s[$!#@0~!#@0>eO2S:!+p3H:W!#@0~!#@0$!tXP!#@0h!tAP!#@0Ve!#?O%e!#@07!sD-!#@02!sA-!#@0:T!#@0Uu!{~%!s7,w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!#8Cm!s~$8uQ:!%\T/8w!s73{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73!xJ39!xJ39z!s73|!s73!x[4~!s7%!zGg!s|$!#?b&R!#?,$R!#?b6!sB,!#?b1!s?,!#?b5uQ:V!#?b2u!#?0+SfRO4S:!%ba-!'l^&fR!#?h2!s^-TfSO4S:!%bv-8tfTO!#?h'tfU!#?h+tQ!#?h'!t++V!%G&;!sH'U!#?t~!#?tAtO2S:!,$wH:Z!#?t~!#?t$!tXP!#?th!tAP!#?tVt!#?;%t!#?t7!sD-!#?t2!sA-!#?t:V!#?tUw!|8%!s7,{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73!xJ39z!s73|!s73!x[4~!s7%!#8Bk!s|$8wQ:!%YG/8{!s73}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73!xJ39z!s73|!s73!x[4~!s7%!z4e!sz$!#?N&!%rE$f!%r}6!sB-!#?N1!s?,!#?N5wQ:Y!#?N2w!#>n+UfTO4S:!%_C-3jfT!#?H2!sX-VfUO4S:!%_L/vf!}I$!s3'W!#?H+vQ!#?H'3jfX!%$~;j!s[$!#?<~!#?<>vO2S:!,9QH:]!#?<~!#?<$!tXP!#?<h!tAP!#?<Vv!#>[%v!#?<7!sD-!#?<2!sA-!#?<:X!#?<U{!{~%!s7,}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73!x[4~!s7%!#7ui!sz$8{Q:!%Un/8}!s7292!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73!x[4~!s7%!yyc!sx$!#>n&!-Nx$fV!#>n6!sB,!#>n1!s?,!#>n5{Q:\!#>n2{!#><+WfVO4S:!%[Y/zfV!#>n2!sX-XfWO4S:!%[h/yfXO!#>n'yfY!#>n+yQ!#oz+zfZ!#oz;z!s[$!#>n~!#>n>yO2S:!,J'H:`!#>n~!#>n$!tXP!#>nh!tAP!#>nVy!#>5%y!#>n7!sD-!#>n2!sA-!#>n:Z!#>nU}!{~%!~,,2!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73!x[4~!s7%!#7bg!sx$8}Q:!%RO02!s737!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73!x[4~!s7%!yfa!sv$!#>H&X!#=k$X!#>H6!sB,!#>H1!s?,!#>H5}Q:_!#>H2!,YP,YfXO4S:!%X%-2;fX!#>H2!sX-ZfYO4S:!%X8-8|fZO!#>H'|f[!#>H+|Q!#>H'2;f\!#>H:2;!s[$!#>H~!#>H>|O2S:!,Z]H:c!#>H~!#>H$!tXP!#>Hh!tAP!#>HV!,]Y%8|!#>H7!sD-!#>H2!sA-!#>H:\!#>HT92!{~%!s7,7!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#7Oe!sv%2Q:!%O007!s73:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!yS_!st$!#=z&Z!#=E$Z!#=z6!sB,!#=z1!s?,!#=z492Q:b!#=z192!#=H+[fZO4S:!%TQ-91fZ!#=z1!sX/\f[O4S:!%T`-90f\O3!s3,]!#=z'9!,:=$!s~'^!#=z:91!s[$!#=z~!#=z=90O2S:!,k7H:f!#=z~!#=z$!tXP!#=zh!tAP!#=zU9!,n3%90!#=z6!sD/!#=z1!sA/!#=z:^!#=zU7!{~%!s7,:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#7<c!st%7Q:!%Ki0:!s73>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!y@]!sr$!#=T&!&[%$f!&[a6!sB-!#=T1!s?,!#=T57Q:e!#=T27!#<z+]f\O4S:!%Py-3Pf\!#=T2!sX-^f]O4S:!%Q0-96f^O!#=T'6f_!#=T+6Q!$'b+Pf`!$'b;P!s[$!#=T~!#=T>6O2S:!,{iH:i!#=T~!#=T$!tXP!#=Th!tAP!#=TV!+hM$Q9!+i-6!sD0!#=T2!sA-!#=T:`!#=TU:!{~%!s7,>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#7%a!sr%:Q:!%HJ0>!s73B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!y,[!sp$!#=-&!01m$f^!#=-6!sB,!#=-1!s?,!#=-5:Q:h!#=-2:!#<T+_f^O4S:!%MI-99f^!#=-2!sX-`f_O4S:!%MX-98f`O!#=-'8fa!#=-+8Q!#S\+9fb!#S\;9!s[$!#=-~!#=->8O2S:l!#:9Hl!#=-~!#=-$!tXP!#=-h!tAP!#=-V!+`V$Q9!+a46!sD0!#=-2!sA-!#=-:b!#=-U>!{~%!s7,B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#6n_!sp%>Q:!%E'0B!s73E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!xrY!sn$!#<`&!/A3$f`!#<`6!sB,!#<`1!s?,!#<`5>Q:k!#<`2>!#<-+af`O4S:m!#<`-=f`!#<`2!sX-bfaO4S:n!#<`-;fbO!#<`';fc!#<`+;Q!#<`+=fd!#<`;=!s[$!#<`p:A!#96A@!#<'~!#<'$!#;V&S:o!t[H!#<-h!tD,p!tDH!#<1O:EQ1kQ9;!#<%7;O2S:q!sG'!#<+2!sD$r!sD'!#</:d!#</UB!{M%!s7,E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#6&]!sn%BQ:m!t#0E!s73H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!x_W!sl$!#;a&b!#;+$b!#;a6!sB,!#;a1!s?,!#;a5BQ:n!#;a2B!#;/+cfbO4S:s!#;a-Afb!#;a2!sX-dfcO4S:t!#;a-@fdO!#;a'@fe!#;a+@!#;a,Aff!#;a;A!s[$!#QC~!#QC>@O2S:u!#NNHu!#<>~!#<>$!tXP!#<;h!tAP!#QCV!'oh$Q9!'pF6!sD0!#<=2!sA-!#<::f!#<:UE!{~%!s7,H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#6H[!sl%EQ:s!s}0H!s73K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!xLU!sj$!#;l&!&yz$f!&zZ6!sB-!#;l1!s?,!#;l5EQ:t!#;l2E!#;:+efdO4S:v!#;l-Dfd!#;l2!sX-ffeO4S:w!#;l-CffO!#;l'Cfg!#;l+!s9$!s~+h!#;l;D!s[$!#;l~!#;l>CO2S:x!#8wHx!#;l~!#;l$!tXP!#;lh!tAP!#;lV!/;8$Q9C!#;l7!sD-!#;l2!sA-!#;l:h!#;lUH!{~%!s7,K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#65Y!sj%HQ:v!s{0K!s73M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!x9S!sh$!#;F&f!#:i$f!#;F6!sB,!#;F1!s?,!#;F5HQ:w!#;F2H!#:l+gffO4S:y!#;F-Gff!#;F2!sX-hfgO4S:z!#;F-FfhO!#;F'Ffi!#;F+FQ!#;F+Gfj!#;F;G!s[$!#;F~!#;F>FO2S:{!#8QH{!#;F~!#;F$!tXP!#;Fh!tAP!#;FV!'F\$Q9!'G:6!sD0!#;F2!sA-!#;F:j!#;FUK!{~%!s7,M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#5zW!sh%KQ:y!sy0M!s73O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!w~Q!sf$!#:x&h!#:C$h!#:x6!sB,!#:x1!s?,!#:x5KQ:z!#:x2K!#:F+ifhO4S:|!#:x-Jfh!#:x2!sX-jfiO4S:}!#:x-IfjO!#:x'Ifk!#:x+IQ!#:x+Jfl!#:x;J!s[$!#:x~!#:x>IO2S:~!#8'H~!#:x~!#:x$!tXP!#:xh!tAP!#:xV!/PD$Q9I!#:x7!sD-!#:x2!sA-!#:x:l!#:xUM!{~%!s7,O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#5gU!sf%MQ:|!sw0O!s73Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!wkO!sd$!#:R&j!#9u$j!#:R6!sB,!#:R1!s?,!#:R5MQ:}!#:R2M!#9x+kfjO4S;0!#:R-Lfj!#:R2!sX-lfkO4S;1!#:R,4WflO3!s3,m!#:R'4WQ!#:R+Lfn!#:R;L!s[$!#:R~!#:R7:?!#7RH?!#:G/S;2!#:Jw!t[+:o!#9x`!uLP!#9x&S;3!#9{M4W!#9B$4W!zj$S;4!#9~1!sG$:q!#9v-!sZ/{O2S;!18V%!#9y1n!#9yUO!{M%!s7,Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#4{S!sd%OQ;0!su0Q!s73U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!wXM!sb$!#9S&l!#8v$l!#9S6!sB,!#9S1!s?,!#9S5OQ;1!#9S2O!#8y+mflO4S;6!$rT-^fl!#9S2!sX-nfmO4S;7!#M#-NfnO!#M#'Nfo!#M#+N!#9S+3^fp!$rT;^!s[$!#M#~!#M#>NO2S;8!#78G;8!#M#~?Q5DQ!tXQ!#M#g!tAQ!#M#V!&q3$Q9!&qi6!sD0!#M#2!sA-!#M#:p!#:+UQ!{~%!s7,U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#5AQ!sb%QQ;6!ss0U!s73X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!wEK!s`$!#9^&!&s3$f!&sk6!sB-!#9^1!s?,!#9^5QQ;7!#9^2Q!#9++ofnO4S;9!#9^-Zfn!#9^2!sX-pfoO4S;:!#9^-PfpO!#9^'Pfq!#9^+PQ!#9^+Zfr!#9^;Z!s[$!$YJq>!#7|A=!#9%`;2!t-H!#^Xh!#MW+;!tDH!$XuPDQ1kQ9!&j31;4!s<'!#8J2PO2S;<!sD'!#8M:r!#8MUU!zm%!s7,X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#3uO!s`%UQ;9!sq0X!s73Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!w2I!s^$!#8#&!43Y$fp!#8#6!sB,!#8#1!s?,!#8#5UQ;:!#8#2U!#7M+qfpO4S;=!#]4-Tfp!#8#2!sX-rfqO4S;>!#8#-SfrO!#8#'Sfs!#8#+S!#8#+9Tft!#]4;T!s[$!#J_~!#J_>SO2S;!#ZqH;?!#J_~!#J_$!tXP!#J_h!tAP!#J_V!2T}%9S!#J_7!sD-!#9;2!sA-!#98:t!#98UX!{~%!s7,Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#4sM!s^%XQ;=!so0Z!s73]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!vwG!s\$!#8j&!07D$fr!#8j6!sB,!#8j1!s?,!#8j5XQ;>!#8j2X!#88+sfrO4S;@!#8j-Wfr!#8j2!sX-tfsO4S;!/RF-9VftO!#8j'Vfu!#8j+VQ!#8j+Wfv!#8j;W!s[$!#8j~!#8j>VO2S;B!#5uHB!#8j~!#8j$!tXP!#8jh!tAP!#8jV!1m%%9!&E06!sD0!#8j2!sA-!#8j:v!#8jUZ!{~%!s7,]!s73_!s73b!s73e!s73h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#4`K!s\%ZQ;@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vd3@!vdH!sZ$!#8D&!&u>$f!&uv6!sB-!#8D1!s?,!#8D5ZQ;A!#8D2Z!#7j+uftO4S;C!#8D,!/q0&ft!#8J2!s^-vfuO4S;D!#8J-YfvO!#8J'Yfw!#8J+YQ!#8J'!t++x!&6u;!sH'w!#8V~!#8VAYO2S;E!#5aHE!#8V~!#8V$!tXP!#8Vh!tAP!#8VVY!#7u%Y!#8V7!sD-!#8V2!sA-!#8V:x!#8VU]!|8%1!#4_-A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_2A!#4_L!vQ+C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQ3C!vQF!sX$!#80&!&n2$f!&nj6!sB-!#801!s?,!#805]Q;D!#802!1p8,wfvO4S;F!#IN-\fv!#8&2!sX-xfwO4S;G!#8&-[fxO!#8&'[fy!#8&+!2#0$!s~'z!#IN;\!s[$!#7v~!#7v>[O2S;!-Q=H;!-T2~!-T2$!tXQ!#7vh!tAP!#7vV[!#7=%[!#7v7!sD-!#7v2!sA-!#7v:z!#7vU_!{~%1!#4:-D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:2D!#4:J!v>+F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>3F!v>D!sV$!#7P&!/zP$fx!#7P6!sB,!#7P1!s?,!#7P5_Q;G!#7P2_!#6v+yfxO4S;!/di-3Ufx!#7P2!sX-zfyO4S;!/dx-9^fzO!#7P'^f{!#7P+^Q!#|e+Uf|!#|e;U!s[$!#7P~!#7P>^O2S;!-$|H;!-'q~!-'q$!tXQ!#7Ph!tAP!#7PV!3#t%9!%u-6!sD0!#7P2!sA-!#7P:|!#7PUb!{~%1!#4#-G!#4#2G!#4#2G!#4#2G!#4#2G!#4#2G!#4#2G!#4#2G!#4#2G!#4#2G!#4#2G!#4#2G!#4#2G!#4#H!v'+!/WL2!s72h!s73j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!v'?!sT$!#7&&z!#6M$z!#7&6!sB,!#7&1!s?,!#7&5bQ;J!#7&2b!#6P+{fzO4S;!/Vq-!0Hi%fz!#7/2!s]-|f{O4S;!/W,-9`f|O!#7/'`f}!#7/+`Q!#GY+!t'&~!#G^;!sG&}!#79~!#79A`O2S;!,>uH;!,Aj~!,Aj$!tXQ!#79h!tAP!#79V!21k%9!%o_6!sD0!#792!sA-!#79:~!#79Ue!|5%1!#3{-J!#3{2J!#3{2J!#3{2J!#3{2J!#3{2J!#3{2J!#3{2J!#3{2J!#3{2J!#3{2J!#3{2J!#3{F!up+!/Ic2!s72j!s73l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!up=!sR$!#6k&!&o;$f!&os6!sB-!#6k1!s?,!#6k5eQ;M!#6k2e!#64+}f|O4S;!/I0-9df|!#6f2!sX-~f}O4S;!/I?-9cf~O!#6f'cp+01@!#6i+cQ!#6i+dp+01A!#6g;d!sa'!#6e~!#6e>cO2S;!+XJH;!+[?~!+[?$!tXQ!#6eh!tAP!#6eV!27`%9c!#6e7!sD-!#6e2!sA-!#6e9!ys$!#6hUh!|2%!#3e/!/C52!s72n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#3eA!u]+!/<&2!s72l!s73n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!u];!sP$!#6B&~!#5e$~!#6B6!sB,!#6B1!s?,!#6B5hQ;P!#6B2!29F+p+01@f~O4S;!+P}-9gf~!#6E2!s[1A!#5D$4S;!+Q'-9f!#5z&!s6/B!#6N+!3T;$!t2&p+01C!#6N;g!sa'!#6N~!#6N>fO2S;!+NBH;!+Q7~!+Q7$!tXQ!#6Nh!tAP!#6NV!%PG$Q9!%P}6!sD0!#6N2!sA-!#6N=C!#6NUj!|>%!#3^/!/5`2!s72p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#3^?!uJ+!+GJ2!s72n!s73p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!uJ9!sN$!yR&!#3n$2Q1k!s0$!yV6!sH4!yZ1!sE4!#6:5jQ;S!#6:2j!#5]/!5Dp%4S;!+G2-3M!#5]&!#6@/!sa1!5EX$O4S;!+G;-9i!#5l&!s6/D!#6@+!,Ua,!t5%E!#e_;M!sa'!#6@~!#6@>iO2S;!+DRH;!+GG~!+GG$!tXQ!#6@h!tAP!#6@V!,U-%9!,Ug7!sD/!#6@2!sA-!#6@=E!#6@Ul!|D%!#3c/!+Bj2!s72s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!#3c=!u7+!+=Z2!s72p!s73s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!u77!sL$!#5r,C!#51'C!#5r9!sH0!#5r4!sE0!#5r5lQ;V!#5r2l!#57/D!sm%4S;!+=B-3y!#57&!#5r/!sa1E!#4h$4S;!+=E-9k!#5F&!s6/F!#5r+!,0o,!t5%G!#5r;y!sa'!#5r~!#5r>kO2S;!+:PH;!+=E~!+=E$!tXQ!#5rh!tAP!#5rV!,0<%9!,0u7!sD/!#5r2!sA-!#5r=G!#5rUn!|D%!#3P/!+8h2!s72u!s73w!s73z!s73|!s73}!s73~!s7%!#3P;!t|+!+3X2!s72s!s73u!s73w!s73z!s73|!s73}!s73~!s7%!t|5!sJ$!#5L,E!#4c'E!#5L9!sH0!#5L4!sE0!#5L5nQ;Y!#5L2n!#4i/F!sm%4S;!-k]/!3]W+1E!#5R2!sg1G!#4H$4S;!+3O-9m!#4~&!s6/H!#5R+!st$!t;5I!#5X:!sK/H!#5^~!#5^AmO2S;!+0rH;!+3g~!+3g$!tXQ!#5^h!tAP!#5^Vm!#4}%m!#5^7!sD-!#5^2!sA-!#5^=I!#5^Up!|V%!#3O/!+/22!s72w!s73z!s73|!s73}!s73~!s7%!#3O9!ti+!+%z2!s72u!s73w!s73z!s73|!s73}!s73~!s7%!ti3!sH$!#58,G!#4O'G!#589!sH0!#584!sE0!#585pQ;\!#582p!#4O/!5mw$O4S;!+%b-3p!#4O&!#52/!sa1I!#3t$4S;!+%k-9o!#4X&!s6/J!#52+!,g/,!t5%K!#C^;p!sa'!#4~~!#4~>oO2S;!+#&H;!+%w~!+%w$!tXQ!#4~h!tAP!#4~V!,fT%9!,g57!sD/!#4~2!sA-!#4~=K!#4~Us!|D%!#3&/!'}B2!s72z!s73|!s73}!s73~!s7%!#3&7!tV+!'x22!s72w!s73z!s73|!s73}!s73~!s7%!tV1!wj/!~-%!#3o&I!#4X9!sH0!#4X4!sE0!#4X5sQ;_!#4X2s!#3u/J!sm%4S;!'wr-9r!#3u&!#4X/!sa1!5{I%4S;!'w{-9q!#4+&!s6/L!#4X+qQ!#4X'!t5%M!#oF;r!sa'!#4X~!#4X>qO2S;!'u:H;!'x/~!'x/$!tXQ!#4Xh!tAP!#4XVq!#3w%q!#4X7!sD-!#4X2!sA-!#4X=M!#4XUu!|D%!~o0!'sR2!s72|!s73}!s73~!s7%!~o6!tC+!'nB2!s72z!s73|!s73}!s73~!s7%!tC/!#422K!#3I'K!#429!sH0!#424!sE0!#425uQ;b!#422u!#3O/L!sm%4S;!'n&-3e!#3O&!#42/!sa1M!#3$$4S;!'n3/t!#3^&!s6/N!#42+!+ti,!t5%O!#Ad;e!sa'!#42~!#42>tO2S;!'kJH;!'n?~!'n?$!tXQ!#42h!tAP!#42V!+t&%9!+tc7!sD/!#422!sA-!#42=O!#42Uw!|D%!~\0!'ib2!s72}!s73~!s7%!~\4!t0+!'dR2!s72|!s73}!s73~!s7%!t0,!#3d2M!~{+M!#3d9!sH0!#3d4!sE0!#3d5wQ;e!#3d2w!#3%/N!sm%4S;!'d:-9v!#3%&!#3d/!sa1!6<U%4S;!'dC-!tg%O!#3d'!s6%P!#3d'4!$`T,!t5%Q!#@p;v!sa'!#3d~!#3d789!|d';;!#3/v!t-,:p!~]`!so,!sSF!~]+S;i!~`N4^O2Q;<!~X2!s<$:r!~P/4!$_F%4!$_F$S;j!~S;Q!~SVz!{3%!}80!'^a2!s72~!s7%!}82!su+!'YQ2!s72}!s73~!s7%!su'!~,3O!}D+O!~,:!sH0!~,5!sE0!~,6zQ;h!~,3z!}J0!6F~$O4S;k!~,/y!}J'!~,0!sa1Q!|{%4S;l!#>k-x!}Y'!s6/R!#>k+!1qu,!t5%S!~,<y!sa'!#>k~!#>k>xO2S;m!#;vHm!#>k~!#>k$!tXP!#>kh!tAP!#>kV!1oM%9!$s|6!sD0!#>k2!sA-!#>k=S!#3>U|!|D%!~60!'Tq2;h!~63!sb+!'@]2!s72~!s7%!sb%!~p3Q!~/+Q!~p:!sH0!~p5!sE0!~p6|Q;l!~p3|!~50R!sm%4S;n!#sU-_!#qs+Q!~v3!sg1S!}l%4S;o!~v/{!~J'!s6/T!~v,{Q!~v+!t;/U!#sU;!sK-T!#3&s:C!}HB!%R&a;3!t-H!}{E;i!soH!}QP:F!|h${!zA1;5!s<'!z5+;j!s9'!}9>U!}9V}!ze%!|D0l!|D1!sO+!'5I2;!'5I&!|k3S!|&+S!|k:!sH0!|k5!sE0!|k6}Q;o!|k3}!|&0!6ZV%4S;p!|k:S!|k3!sg1!6[D$O4S;q!|k-2f!|9'!s6/V!|k+2f!|k9W!|kGV!#<o~!#<o:6!-TQH6!-WF~!-WF$!tXQ!#<dg!tAQ!#<dU2!$QD%2!$Q}7!sD/!#<d1!sA/!~Q>W!~QV~!|K%4!3,c/9~Q;p!s<$!~'3U!}B+U!~':!sH0!~'5!sE0!~'6~Q;q!~'3~!}B0V!sm%4!~$-!4\v,!}E$!~$0!sd1!tr$VO4!}}/<!}K'!s6/X!}},!4F^$!t84Y!%Up;!sK-X!#Gn~!#Gn@2<O2S;r!#DyHr!#Gn~!#Gn$!tXP!#Gnh!tAP!~0W!0yC$Q2!0yy6!sD0!~03!sA-!~0>Y!~0L4`Q7l!}d3V!|{+V!}d:!sH0!}d5!sE0!tv-!34m71!30m;!sFC1!sFa11!t-~!sF~!sF~!sF~!sFu!x-~!x-~!x-~!x-~!x-w!sF~!sFh!yv~!yv~!yv~!yv~!yv'!#:%-!4T[+!#9{4!sB-!#9u0!s?-!#9o'Q1nQ:0Q:!6'<+39Q!4c=$5O2Q1^f4O5f0!tG,!4ID'!tG&!3C>'9p+03;p+03:!sg&6O2S;sQ1^f5p!4gj&3Q;s!3BG8;s!#=V$1O!sI%O2S;!3BG&S;!3B&'X!sO+;!3BJ&S;vO2S;w!sI'_!sI/!3BM/;x!uh%!3BM1!sx/!3BMC!t&/!3BME!sU/!3BM:!sJ/!3BM4!sD-!3BM5;s!3BM9;s!3BMZ1Qf8O2S;y!3BPN;s!3BPC51Q;wQ;x!s/$uQ;!,_m$!4ts4!36mx!#u5%!36m&S;z!#FnA6!#I6/S;{!3>hb!36^$!3>n&86O3S;|!#GuG!s[%;|!4|Z$;}!so0!#Ka$1WO2O3!#H>+!31HG!wG&:4!z+%f1Q1Of1f!|9$!%-Y$!}E$~!2u=$<0!58D%W!x{'!#4e$!31C+f0f7Q1Q!7`+$212=Q;u!4|j'p-0!3?W0!3==1{Q8AO3!3=22<!y--1!y-Z;zQ84!3EtZ!y<B5!s+-2Q87O3S<!5=Q'~O2O3!ws$!3<D'!3=|96O6S<3!389a!3=X$!3I3+!3=XM!zG+O8O8S<4!37xMJ!s+$Ki2N4__p!~y%N!x[31jQ:2f!68/+3IQ8>!v?$f1O2!#9L%Q8H!2jt%!5%H%3f4O2S<5!38M0S<6!z95!3Dx-!s+$Nf0!so$QQ7qO2S<7Q1kf7Q9PO!7Uq+!zl&p!#mD%2bO8!#P>%!u52!zDg84Q!#3J0!sdP<3!#3dF<!xj'S<8!ycc2!yc$!3>cP!#4I$!3>X/S<9!ycU!y[;f3Q:!y[%f!2nt%8>O2S<!1mM%4!3>|-<5!3>|8S<;!yUJ8@!sq$x!4YW$!yJ:Y!yJ'!#=:%!3?D$3O!uL%Lf!#aS&!#B|&!#Aw+!#B|1!s?,!#<1%Q1nQ:GQ:H!#Bz+;!#=6%!t_$^f6!#Bz,4W!4[N+!t%&!#Bz';p+03=p+03<Q;yQ1^f7p!5&d&5Q;y!#Bp9y!#8Q+y!#Bp$<<!#Bp&<!61B%Q4X!sO+<<!#Bp&<!w\$?!sI'_!sI/!#Bp/<@O2S<A!#Bs6!s{-!#BsD!t,-!#BsF!sU-!#Bs;!sJ-!#Bs5!sD,!#Bs6y!#Bs:y!#Bs]:!3^BP;y!#BpBS<BQ51Q<?Q<@Q4TQ<=Q<>!tV&!#Bs~!#Bs+!$7z%!#Bs'<C!#BsG!#cQ&S<D!3Z]j:?!#=@$!#BpI!#Bb74Y!#Bb]!2|b&!5=_$WO2Q!#Ba&!#BV&!t,$!#BV:9!#BV0<>!#BV;!#:jf<C!#B00!#>oV!#>g<5f3O2Q!#=|K!#=q$9Q9;O!#7M,9!#7M'Tp+02d!#=q~84Q!zH0!#;9r6O2Q!#:TQ4W!4ca$!v,:[!#:T-<<Q6<O2S<Eef5!#:W0!#:;&!#9Q+{O!#9QV<AQ<BQ4T!#3s$!uY0!3YI-1!#3kv!$Cv%!#3k+F!#3kG!$Cy'<G!#C<[84Q!#Bg0!u5W:!#4FS!#Iy'!3Z;Q!zI'!we/::!3g>$!#BB$!x~$8=Q1Of2f3O2S<!2FV%1OQ<H!3fp$4O!3fpL8@!za8O!3f]&<@e!#4t}F!#4t~8!#4tY{!#4t~!#4tBG!#4t}9!#4tU^!#4tI!#4i3!4'i=G!#e:/!sF2212L!s+$!3`v-C!s+$6O4i2O3Fsl!s5$Oi2P3Fsv!s3$P!5Ov&1!tD'!5Ov+!6W1+o!61044hQ1^Q4j!5N&34jQ1^g02SZS<I!sD$g02TfS<J!sI+!3_]+nO4Q1jQ!sB/!6WA,!sB3!#G]'2:!sB$g02V3S<K!sc,!6Uh3!si$4NQ!sK+1!6UZ54!xJ%Q1jQ3?!sQ0!6U`3!sQ-!tg,g02W?S<LQ1RQ5BO1S<M!u23g02XVS<NQ3i!sA&K!sA-YnS<OQ1RQ3XO1S<P!sI%!vs/w!5g]+lO5Q1I!v3,!6Ya,4!#GV8Q!6\0'30O2f;!t$,2!x6;3!x6%Q!x1&!u@,3!x+>3!x+>3!x+4!uy,3!x#G4!x#M4!x#J3Q<LQ!wr43Q!wm73Q<OQ!w`43!w`=3!w`H!ss/4!w:;4!w:>4!w:>4!w:>4!w:G5!w:M5!w:J4!w:84!w:84!w:84!w:=4!w:E!{r-4!$8|$!5UW+!wE:7!wE>7!wE>7!wE>7!wEG8!wEM8!wEJ7!wE87!wE87!wE87!wE=7!wEF!tE/8!vw>8!vw>8!vw>8!vwG9!vwM9!vwJ8!vw88!vw88!vw88!vw=8!vwC!{<-8!{<$!tP+:!w&>;!w&>;!w&>;!w&G<!w&M<!w&J;!w&8;!w&8;!w&8;!w&=;!w&D!tC/<!vY><!vY><!vYG=!vYM=!vYJ<!vY8<!vY8<!vY8<!vY=<!vYA!z[-<!z[1>!vd>?!vd>?!vdG@!vdM@!vdJ?!vd8?!vd8?!vd8?!vd=?!vdB!tA/@!v;>@!v;GA!v;MA!v;J@!v;8@!v;8@!v;8@!v;=@!v;?!yw-@!yw1B!vF>C!vFGD!vFMD!vFJC!vF8C!vF8C!vF8C!vF=C!vF@!t%/D!uuGE!uuME!uuJD!uu8D!uu8D!uu8D!uu=D!uu=!y;-D!y;%!t4'F!v$GH!v$MH!v$JG!v$8G!v$8G!v$8G!v$=G!v$>!uQ2I!uQMI!uQJH!uQ8H!uQ8H!uQ8H!uQ=H!uQ;!xQ-H!xQ$!u\/K!u\ML!u\JK!u\8K!u\8K!u\8K!u\=K!u\<!t|2M!t|JL!t|8L!t|8L!t|8L!t|=L!t|9!wX-L!wX$!u//O!u/JO!u/8O!u/8O!u/8O!u/=O!u/:!t9/P!tO8P!tO8P!tO8P!tO=P!tO7!vV-P!#:p0R!tZ8S!tZ8S!tZ8S!tZ=S!tZ8!t7/T!t78T!t78T!t7=T!t75!ui-T!ui1V!tB8W!tB8W!tB=W!tB6!sw/X!sw8X!sw=X!sw3!u9-X!#9Y0Z!t&8[!t&=[!t&4!s_/\!s_=\!s_1!ta-\!#X=0^!sj=_!sj2!#m2'4qQ4rO2S<Q!s4$!62$$!$j1%f2f1O4Q4pO3!71U%1O2S<RQ1Hp+03bQ4sf3!6c1$4uf3f2O2O1O3f0!sn&7<!sb/4!7:5$_Q4sf6!s\+6f5O2O1S<S!6IN6!sP$!#r4'!s_&<SO2S<T!6IV4!sT-<T!6IZ6!sG1!6I^D!sw2!6Ib$<U!$1u>!t23!78Q,<V!$1|;!s\3!78U$<W!$2'5!sQ3!78Y$<X!$22/!sK2!78]%<Y!$1x/!wN'!+ns+<S!6c_$<ZO2S<[!sT8jO3Q!sF%\!$2UM4sf8!6ca4!xq%8f7O2O1Q!77T+pB!$2h-S<]O2S<^!tZ5w!u00!77E+S<_O2S<!w;$aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<gO2S<hO2S<iO!6K9&<iQ4TQ<UQ<h!s8'g!s8$VQ<f!s8'e!s8$WQ<d!s/$XQ<c!s/$YQ<b!s/$[Q<a!s/$\Q<`Q51Q<^Q<_g02[DS<j!u&$]f6Q<j!vU-!}417f0!}4'!vl57!vl%7!vl47f6!vl%!s4&0!}K%!vw/f5Q5h!}Z'A!t0+!}]%5O2S<k!w25!yh%3S<l!w9,<SO3S<mO2S<nO2f1Q5hQ<kQ<nf0!s1$lQ<mQ5R!sm,O2!s5&<SO2!6]v,3!s$;i2Q2H!#u;$Q!#u\$!6F+1!#u4,!#vP$!uY%!yP%!vy&<Q!#4`%aQ4sf!v;,2f1!v;%!#@0$pB1!s`$1128Q!6u^-`!#pa:`!#h-,S<oQ!#<E-`!#`40S<p!sE3!#Xv-S<q!sE2!#RD/S<!xl$!#9s'`!#LN6S<sQ!#I~1a!#GH<S<tQ!#EM1a!#CD<S<u!tn2!#@B%S<v!s?3!#=p$S<w!u%2!#;v%S<x!vc3!#:T0S<y!#:W+`!#:W0S<zO2S<{O2S<|O2S<}O2S<~O2S=0O2S=1O2S=2O2S=3O2S=4O2S=5!$2C-_!u_$!xD1p+03\p+03YQ4h!6\P9h!#9|+h!$Do$=6!#9x4!sL&=6!#9t6!sC,!#9pD!so-!#9l$=7!#9l?!t&-!#9h,=8!#9h<!sX-!#9d$=9!#9d6!sM-!#9`$=:!#9`0hO2S=;!sJ&!#9_%=<!#910hQ4hO3S==Q5yO2S=>!sE4!$DxU4hQ!6\eNh!$Dq0S=?O2S=@O2S=AO2S=BO2S=CO2S=DO2S=EO2S=FO2S=!6\z+=GQ4TQ=7Q=F!s8'E!s8$8Q=D!s8'C!s8$9Q=B!s/$:Q=A!s/$<Q=@Q51Q=>Q=?Q5hQ!v+$!#5t&h!#5p'1xO2S=H!#5k:!%+^C!$XpE!$_M%!4Qs1!4HP4!s/$!7F_?=IO2S=!3WP+!%%L:!yA$=I!%$T+Q=;e!uAbNQ12Q=J!4l34!tU@OQ=!4kQ,!t]+!sA+5t!sA&e!{9&!$Rc$^!6r8$<oQ=5!#3S9!#8X%!#3S-j!#3S9j!#3S+j!#3S%K!#3S4!sL&=K!#3S6!sC,!#3SD!so-!#3S%L!#3S?!t&-!#3S-M!#3S<!sX-!#3S%N!#3S6!sM-!#3S%O!#3S0jO2S=P!sJ&!#3S&Q!#340j!$QG+S=R!sB4jO3S=S!sE&T!#3VNj!#3VOj!#3V-S=UO2S=VO2S=WO2S=XO2S=YO2S=ZO2S=[O2S=\O2S=]O2S=^!#3Y+^!~{$LQ=]!s8'\!s8$MQ=[!s8'Z!s8$NQ=Y!s/$OQ=X!s/$QQ=W!s/$RQ=VQ51Q=TQ=UQ5hQ!uw$!#3b&jO2Q!#3W<!#3Y{S!#3Y3!4^W-SQ93!#3_<!#3c$_O2S=`!#3cI_!#3c-P!#3ch`!#3cT_!#3c<_!#3c2K!#3c%Z!#3c%pQ=4g02[^S=a!#3h5!#D~,p+03\f!$;}/!#II+!#J_&!#EW1=bQ4pO3S=c!7j-%2nO2S=dg02]6S=e!vg&!7zK33gO3O1S=fO1S=gO2S=h!|d$!{m$=gQ!7zN>3cQ1bQ=fO1O2S=i!#5M'=iQ!sq%j!7Ic9!sR'=j!7Ic,S=k!tH&4mQ=bQ=bO3S=l!s:,!up,!#H&/=m!sQ$!sN6!#H30=n!sN;!#H<6=o!s|<!#HB4S=p!sT<!#HB4S=q!sT;!#HE&=r!sH<!#HN%=s!sH<!#HW%=t!sH%4!&E`3S=uO2S=vQ!xZ/!y05h!y0%wO1S=x!xwAd!xw$w!xw%!$ed+=yQ=xO2S=z!xw;!sR&=z!xw0{Q=e!#Ja+c!x7,!7O\0=|!sv$!sN-!7H|GiO3S=}!7H|5c!7-b==}O!7H|Kc!7H|8!tF$~!6nl3c!7-a+!sD9!7-a&!sD'!sA-!7-a&!sA%!xP->0Q=vQ!v?2d!v?JjO3S>1!v?6d!v?>>1!v?Md!v?9!tF$2!uy4d!v?,!sD9!v?'!sD'!sA-!v?'!sA%!v?/3!yz$!6uU3f!70:5>4!sF,e!7/@4>5Q=vQ!sK/f!sK66Q=e!7yh%g!#3x53S>7Q!#U6$!sK%h!#3o5!7zZ3h!#3f5!7zZ'S>8!tg$!s~1i!s~Gi!s~A9Q!#9G0p+03!6k8$>:O2S>;!#3]+>:!#3@@j!7]V$!sh+O2S><!#3G'><Q!sx%=!#3G9!sR'>=!#3G->>!uo$;!#541p+03!5SJ$>?!tdAk!td,!8ec%S>@!td,@Q>?O2S>A!td;!sR&>A!td0BQ=eQ2}Q31Q=v!s/'eQ36Q37Q=v!s/'eQ3<Q3=!s8$!s/%eQ8@Q<!sJ$!s/&!#5u+4!7WKI49O3S>C!7Sw%>D!|S/4!7WN>>C!~7L4!7WN8!tI%E!}q34!7WN,!sD9!~7+E!~704!7WN,!sA%!w&,F!xh$!uT14!89F>!v@-:O3S>G!udM4!ud9!sm$H!uF44!ud-!sD8!ud+H!ud14!ud-H!ud1IQ=e!~9+46!~9=S>J!~<+46!~<=S>K!v_$!sT-7!sT?L!zI07!w/J=O3!w+@S>M!v;07!w/9=O3S>N!vi47!w/-!sD8!w/+N!w/17!w/-N!w/,S>O!v2$!tb18!tb9>O3S>P!tD48!tb-!sD8!tb+P!tb18!tb-P!tb/Q!w@09!t\9?O3S>RO1O5S>S!tA09!t_-R!t_49!t_-R!t_19!t_-R!t_'S>T!vA$!t21:!8B',!tc-@O3S>U!tB4:!tB-U!tB1:!tB-U!tB,V!uy0;!t<9AO3S>W!uy%X!t?0;!t?-W!t?1;!t?-!sA$O2S>Y!uY$!sj1<!8D@,!tC-BO3S>Z!sz1<!sz-Z!sz'[!u90=!st9CO3S>\!u9%]!sT0!sw+!sD&^!tq$!sJ->!sJ,!sx/DO3S>_!sZ%`g02]SS>a!#J#:4EO3O1S>bO1S>cQ1lO3S>d!#<&:4AQ1bQ>b!#;{$e!#;{+eQ>cO2S>f!#;{:!sR&>f!#;{'S>g!uG$dQ!tl1!tc%1O1S>h!t^&i!t^A!sZ-O2S>!#`1+>jQ>hO2S>k!te;!sR&>k!te-l!te$iQ51Q=lQ=uQ5R!#Ql$O2O3S>mi2R2H!#ta$RQ>l!u5$!tj7B!tj,F!tj'n!tj,n!ue,!sE$S>oO2S>p!#_G&>q!t|4!sd&>p!#`:&>r!tz$q!#C9&!tO1C!tO,G!tO'sO2S>t!tR's!tR,!sH+!7d^$S>v!t%$!sQ'!sx%D!sx,H!sV'w!sj,!s:+x!sj&yQ>mi2S3H24!vN$S!vT%!9so$T2H8!s6$TQ>r!u8'!ub+!sf$z!ue$!7fj$S>{!t`$!s:%x!s:&|Q>m!t%3!s{%!%jA'RfEO6i2U3H2!#aD$UQ>gQ>aQ>iQ!x[+!x3;C!8W644G!|A%}!ub%!%K%+>~Q1eQ!s>&?0!x7'?1!x74!sZ&?0!x7'?2Q=vQ?1!x79D!tS6H!tS$?3!t;%4O2S?5!tV&?4Q1eQ!sA'!#r]$S?7!t0$5!x>0E!t#6I!t#%8!sd%9!sq$!s3&:!sq&;!w;1U!w;,Q?2!x83!tj%<!uf$!#t`$S?=!tZ$!s:%:!s:&>!s{<f1!x8'!|}&?1Q!vO/?5Q!uT+?;!x9<E!z{,!5;u$2S?!5fh+??!{-,!sE+@!ug&AO2S?B!x53!sd'?@!u9&CO2S?D!tX$B!x89F!tR,J!t3'EO2S?F!tU'E!tU,!sH+G!tU&H!t%$F!x10G!sx,K!sV'I!sj,!s:+J!sj&K!}I$V3H2!v|%V!|F3Q?D!x14!tq$L!ub$G!ub&M!tZ$!s:%J!s:&N!x1'!s{4f3O6S?O!yK@?<Q!y/+?>Q!sT;!x|,fE!s0&UfLO6i2W3H2!5m9$Wi2X3H2!5m8$X!sb+Ui2Y3H2!#7b$Y!s=+Xi2Z3H1!#4;$Z!s=+Yi2[2H!t0%[f2O5i2\3H19!s7$\i2]2H!#3V$]f<!sY&Zi2^3H1!$-B$^f>O5i2_3H1!sk%_i2`3H1!sQ%`p+02GO5i2a3H1!#5u$ai2b3H1!u:%bp+02SO5i2c3H1!t8%ci2d3H1!uN%dp+02]O5i2e3H1!uK%ei2f2H!tq%f!%'2$!vU&i2g2H!tg%gp+03[!s?&[i2h2H!s2%hfgO5i2i2H!t^%ii2j2H!t]%jfs!sX&]i2k2H!tR%k!s<+R!s+$GfrO5Q=ce!#nXd!8C%&2n!8B$'!#l0;=d!#kx&O4O3fVO9Q5hQ<qQ=3Q!#kW8!#h4+p!#kW&!s9,!#kW+=m!#k@$?P!#k@&fO2S?QQ=eQ=hQ!#iL2mO3S?R!s:-m!s:&S!s:-n!s:$!s7-o!s73p!s73q!s73r!s73s!s73t!s7%!#gG2S?TO2S?UO2S?V!u9${!uB$|Q>0Q?V!s/$3Q=eQ>4Q>5Q?V!s/$6!s8$7Q>8!s8$7Q!#[l$>;Q>>!s8$;Q!#XO-?V!#XO2?V!#XO2?V!#XO2?V!#XO+>DQ>F!t$$DQ!#Rg$>JQ>K!s8$JQ!#QP$>MQ>O!s8$MQ!#MH$>SQ>T!s8$SQ!#J_$>XQ>Y!s8$XQ!#H^$>]Q>^!s8$]Q>`Q>aQ>dQ>g!s8$d!#>T+?VQ>iQ4TQ?RQ?UQ51Q?SQ?T!#D:&mO2O3O3S?W!{c%!#:7%>qQ>r!sb$q!t:$tQ>v!s5$tQ>yQ!sS&!#@83!#A5%>zQ>{!sT$zQ>|!sT<!#@f0!s0$!#@_0!u1%!#;m'?V!#;m/?V!#;m%!t-0!#74:?V!#74&!sT:!#=29!tC;>aQ?BQ?D!s8$!yH$?FQ?H!s5$FQ?K!t6'!#:4:?LQ?M!sT$LQ?N!sT<!#9e$X!uWPX!uWC!#9e0!s0$!tM%!#9W,!s+$!#9P,!s+$!#9I,!s+$[f2!s6&\!s+$!#96,!s+$^f>!s6&_!s+$!#8y&!s3$!:<J$!#8k&!s3$c!s+$!#8]&!s3$!7Jt$!#8P0!s+$!#8J0!s+$hfg!s6&i!s+$!#88,!s+$!#828?P!#82g!&AS,!#8&9?Q!#8&/R!#8&%rQ=2!#8&8!#xh,!#8&&!s9-!#8&,n!#8&%Y!#8&&:O2S?ZQ!#8&8nO3S?[!#8&0!s:$\!#8&0!s:$]!#8,0n!#8,2n!#8,2n!#8,2n!#8,2n!#8,2!-[R4S?^O2S?_O2S?`O2S?a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#803a!#800a!#80&[Q?`!s/$\Q?_Q51Q?]Q?^!#89&n!#89$O3S?b!{l%!#8;0a!#8;0a!#8;&!sS%!#8;Aa!#8;&!sT:!#8;Da!#8;0a!#6v0a!#8;&!t-/!#5b;a!#5b&!sT:!#8;:!tC:!#8;+a!#8;0a!#8;&!t6%!#8;Aa!#8;&!sT:!#8;$c!uWPc!uWC!#8;~!#8;~!#8;yY!#8;h7!#8;CZ!#8;/N!#8;%sQ=1g02]oS?d!#ID6!#|`2Q65Q66f!%Iz+p+02`O!7uq%!%O<%!uG3!7y,E!%Q%864!%{W:!zX$e!%QD,6!%TKH!%Wc'jQ4rf1O2Q<R!$WP,<!%Vx'3!uj,!%PY$!%di%S?!#LF+!v;4!#;H+o!#;H%gQ2}Q!#;=8oO3S?h!#;=0!s:$i!#;=0!s:$j!#;=0!s:$k!#;@0o!#;@2o!#;@2o!#;@2o!#;@2o!#;@1S?lO2S?mO2S?nO2S?oO2S?p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C3p!#;C0p!#;C&hQ?o!s/$iQ?n!s/$jQ?mQ51Q?kQ?l!#;L&o!#;L&O3S?q!#3#$!#;N0p!#;N0p!#;N&!sS%!#;NAp!#;N&!sT:!#;NDp!#;N0p!#:10p!#;N&!t-/!#8u;p!#8u&!sT:!#;N:!tC:!#;N+p!#;N0p!#;N&!t6%!#;NAp!#;N&!sT:!#3t$r!uWPr!uWC!#;N~!#;N~!#;NygeQ?fO4O3fJO;Q5hQ<tQ=0Q4NQ!#:7'`p+03bp!$eY8!#:7'!s@'p+02XO!84;_!86W,!#9UDS?sQ12Q4r!#9H1S?tf0!tu+f1!ta'S?up+03]f!%^i5!#9?,p!#9?%vQ4NQ!$8N'=xO2S?wQ={!#9J0!sQ$x!#9J0!s:$y!#9J0!s:$z!#9J0!s:${!#9J0!s:$|!#9M0p!#9M2p!#9M2p!#9M2p!#9M/S?}O2S?~O2S@0O2S@1O2S@2O2S@3Q?w!sa&!$GC7!9?U$@4O1S@5!$9C@eQ1bQ@!6&Q$@6!#nL'@6Q@5O2S@7!#zX9!sR'@7!$9<-@8Q!$GC-d!$GC:@9Q>3Q@3Q@9!$%$-3e!$D3IkO3S@:!$D35e!$2C=@:O!$D3Ke!$D38!tF$;!$,423e!$+L+!sD9!$&W&!sD'!sA-!$%x&!sA%!#?:,@<Q!$D37g!$D35@=Q>6!vn$=!sO/!$Co3@>Q!$Co'h!$Co7@?Q>9!sp$?Q!$Bx-j!$7e<!$Bx+j!$Bx?@@!}P,>?O2S@AQ>B!t:$A!{42p+040O1O1S@B!z~Al!#t,+!9x$%S@C!{,,CQ@BO2S@D!{,;!sR&@D!{,0EQ!#BK'@3!#BK2@3!#BK2@3!#BK2@3!$AC54!{D>>G!$A3%@FQ>I!v3$F!y\/45!$:]I;!$:]A!s{3!$7@6;O3S@G!{/345!{M-!sD8!{M+G!$3d05!{M-G!{M/S@HQ!$>c-7!$>c=@IQ>L!v7$I!$>>+8!$>>=@J!wD08!v_J>!$>>B@KQ>Q!tW$KQ1j!#G<$O2S@!$?U0:!vy,!$8e$S@MQ>V!s^$M!s^$XQ>YO2S@N!s^0<!$;B,Z!s^%OQ>[!s^$O!s^$]Q>^O2S@P!s^0>!$9#,!$6;$@QQ>`!s^$Q!sM,?!$6r8EO3!sZ%RQ!$6j=F!#9N$SO1S@T!$52$@U!}Q;!$3F$@S!}J%!8J#+@VQ@!vN$W!}J;!sR&@W!$5'+@X!u?$U!tl,>o!tO&YQ1n!#Iz$O2S@Z!sN$YfgfPO1!$~A'4B!yo64f<fQO1!y`&C!z97Q4TQ?xQ@2!s/$yQ@1!s/$zQ@0!s/${Q?~Q51Q?|Q?}!#Kq&p!#Kq+O3S@[pB212S!s+$!#D=$RQ@Z!u?$j!#Ks$O2S@\!s4$zQ>{O2S@]!u<$\Q!$'J1>wO2S@^Q>y!sF$^Q?AfjfS!u_/!%S&7f?fT!u_+F!u_8!tu&V!tu%S@!#G'$!#ML4@]Q!$5@2!tc$`Q>|!tc$`Q?CQ!se;!#M]7@XQ>aQ@YQ!x''!v:&?5Q?7O2S@!s4%<Q?=O2S@b!sK$a!v:3?9O2S@cQ?;!sF$cQ!$,{-F!$3-5J!{3%dO1O!{R$!s0%S@e!$-#$@f!u<1!#L:-@b!u{3!tL%gQ?>!tL$g!z~$e!$,m$@h!sp<!#O/,!y%%@aQ!uW/!uF/@f!v6'FQ?HO2S@i!s4$LQ?MO2S@j!sN$i!v64IO2S@kQ?K!sF$k!v60H!#<++L!#<+$!#<n+!s7&S@l!v/&mfmfV!z&/!%W+7fBfW!z&+I!z&:i2l3H2!&3e$l!z1'!89:$!#Q;4@j!w44!uJ$oQ?N!uJ$o!w4$l!w4&pQ!sp;f3O6S@q!xC@!x2/@hQ@!#T0C!#QW~!#QWDH!s9&!#QW,T!s9&!#QW,^!s9&!#QW,e!u@'!s+$gp+03\!s9&!#QW&h!s6&!#QW&t!s6&!#QW&!s6'!#QW&sO5Q?veQ?uO4O3fGf0O1O;i2m2H!si%mQ5hQ<uQ<~Q3?!#Qg9!#=d2!#dWYM!&>'+M!8]LF1k!9Tq%!8z11f!9_#+p+02O!#S0'?sQ!#Qh$!tv&!#Qh,@rp!#Qh&!uD4!#Qh+q!#Qh$@sQ3?Q=eQ!#Q]5qO3S@t!#Q]0!s:$u!#Q]0!s:$v!#Q]0!s:$w!#Q]0!s:$x!#Q]0!s:$y!#Q`0q!#Q`2q!#Q`2q!#Q`,S@zO2S@{O2S@|O2S@}O2S@~O2SA0O2SA1Q?wQ!#P#$!#O]$A1Q@9Q!#LM$!#L#$A1Q@=Q!#Kc$!#KG$A1Q@?Q!#JP$!#JE$A1Q@AQ!#Hh-A1!#Hh2A1!#Hh2A1!#Hh2A1!#Hh+!#H:$A1Q@FQ!#E`$!#E;$A1Q@IQ!#Dn$!#Ct$A1Q@KQ!#Ci$!#CN$A1Q@MQ!#CC$!#C$$A1Q@OQ!#Bu$!#BZ$A1Q@QQ!#B2$@UQ@X!s8$U!#;5+A1Q@Yfc!#@:3!#FR34f;!#@:0!#Ft4Q4TQ@tQA0!s/$uQ@~!s/$vQ@}!s/$wQ@|!s/$xQ@{Q51Q@yQ@z!#@C&q!#@C-O3SA2!#@E;@\Q@]!u1$\!ua$^Q>y!s5$^Q?Aff!#?v3!uC6>!#?v0!uC6!tN&!#?v&A!$=[$!#?v:!#?e$A1!#?e%!sT;!#?eC!wV$!#<v+A1!#<v/A1!#<v%!t-0!#9::A1!#9:%!sT;!#>;9!tC;>aQ@iQ@j!s8$i!sG$kQ?K!s5$kQ@mfi!#=43!w@6A!#=40!w@=!#=,&A!$B%$!#=,:!#<t$A1Q@oQ@pQ!sT;f3O6SA5!vUP5!vUC!#<i~!#<i~!#<ix@seQ@rO4O3fC!#<i$!sC$!#<c$vQ<}!$3t8<LQ<Mp!#wR%!s3$!#:C,r!#:C$A!;8i$lQ<MO2SA7Q!#wQ8rO3SA8!#:N0!s:$9!#:N0!s:$:!#:N0!s:$;!#:N0!s:$<!#:N0!s:$=!#:N0!s:$>!#:Q0r!#:Q2r!#:Q'SA?O2SA@O2SAAO2SABO2SACO2SADO2SAEO2SAF!#wc2AF!#wc2AF!#wc2AF!#wc2AF!#wc2AF!#:T3F!#:T3F!#:T3F!#wc2AF!#wc2AF!#wc2AF!#wc2AF!#wc2AF!#wc2AF!#wc2AF!#wc/AF!#wc%A8QAE!s/$9QAD!s/$:QAC!s/$;QAB!s/$<QAA!s/$=QA@Q51QA>QA?!#9n&r!#9n0O3SA!%XV$!#x+0AF!#x+/AF!#x+%!sS&!#8f4!#x+-AF!#x+%!sT;!#x+C!uh%!#vg'AF!#vg/AF!#vg%!t-0!#uS:AF!#uS%!sT;!#x+9!tC;!#x+'AF!#x+/AF!#x+%!t6&!#x+@AF!#x+%!sT;!#7h$H!uWPH!uWC!#x+~!#x+~!#x+xA6!$Vum<M!$VuDA7!$4\/>!$4\%wQ<|!#8{9NQ3i!#8{'NQ3i!#8{,s!#8{%I!#8{%3iO2SAJQ!#8{8sO3SAK!#8{0!s:$L!#8{0!s:$M!#8{0!s:$N!#8{0!s:$O!#8{0!s:$P!#8{0!s:$Q!#8{0!s:$R!#8~0!/tz&SASO2SATO2SAUO2SAVO2SAWO2SAXO2SAYO2SAZO2SA[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%3[!#9%0[!#9%&KQAZ!s/$LQAY!s/$MQAX!s/$NQAW!s/$OQAV!s/$PQAU!s/$QQATQ51QARQAS!#92&s!#922O3SA!~^%!#941[!#940[!#94&!sS%!#94A[!#94&!sT:!#94D[!#940[!#7o0[!#94&!t-/!#6[;[!#6[&!sT:!#94:!tC:!#94+[!#940[!#94&!t6%!#94A[!#94&!sT:!#94$]!uWP]!uWC!#94~!#94~!#94yI!#94g!3dr,!#9+:J!#9+/:!#9+%xQ<{Q!$F]7<OQ<P!%f||!%ZU1!s/'3RO1!s$;SA^!#;dD!$$8$A^!%X]1lQ<OO2!#=@nP!tZE!#N=%PO2SA_!t]'SA`!#<z'!w%%!#<z't!#<z%aQA_Q!#<o8tO3SAb!#<o0!s:$c!#<o0!s:$d!#<o0!s:$e!#<o0!s:$f!#<o0!s:$g!#<o0!s:$h!#<o0!s:$i!#<o0!s:$j!#<r%kO2SAlO2SAmO2SAnO2SAoO2SApO2SAqO2SArO2SAs!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r3s!#<r0s!#<r&bQAr!s/$cQAq!s/$dQAp!s/$eQAo!s/$fQAn!s/$gQAm!s/$hQAl!s/$iQAkQ51Q!wd$!#<{&t!#<{4O3SAt!#4V$!#<}0s!#<}0s!#<}&!sS%!#<}As!#<}&!sT:!#<}Ds!#<}0s!#;`0s!#<}&!t-/!#:L;s!#:L&!sT:!#<}:!tC:!#<}+s!#<}0s!#<}&!t6%!#<}As!#<}&!sT:!#<}$u!uWPu!uWC!#<}~!#<}~!#<}yaeQA`O4O3f6!$H9%yQ<zg02_FQ1a!#u-Y!#9J>6L!'OR9!srV5PQ5!7m]7!'B|VL!'BD/8EO3SAv!'5_GAvQ5H!7im/6zO1!'B|/!#x+I6N!'Pd'2L!7m}$!$3<$l!7uf$1`O2SAw!:V|$Aw!;x&+!t?$2O!'5c7f0!+9Q-!:p&$A!$]Y&!t1+<IQ4!t#&4!t#-3!%Dt$AxO2SAy!&1_-!#{W-!&3#/p+03]p+03ZQ4wQ4t!sA'O1SAzQ!%}D5w!$64'4wQAzO2SA{!%}D4!sL&A{!%}D6!sC,!%}DD!so-!%}D$A|Q!%}D>!t&-!%}D,A}Q!%}D;!sX-!%>w$A~!sM-o!sM6!%?j$B!'q/-l!sG/!%}A%B!'U6'!%{j$w!&DK-Az!&DK$B!sP$3!sP4jO3Q!sB%!7H#$!%}LIw!&DC2Az!&D8;O2SB5!sb1wO3SB6!tq-!:${'B7O2SB!sZ$9O2SB:O2SB;O2SB<O2SB=O2SB>O2SB?O2SB@O2SBAO2SBB!%}s'B!#f:$|QBA!s8'@!s8$}QB?!s8'>!s8$~QB=Q4TQB0QB<!s/$1QB;!s/$3QB:!s/$4QB9!s/$5QB8Q5hQB6QB7!%}|&w!&2`+!u9&2!&AO>!$iur!#4k@!#K9@!s%:8h!#KB<!#KH%BCO2!#6b0!$k//!$-5D!s+$!$k/,1kQBCf0!'eb$!$-E1!$k6'AyQ4w!'Pp+!vis?e!vlBF!#7v23b!#7v/!'c#H!:Tf$!9g}K!vH2f1!:OT$Ax!#4v$kQ5V!9g}3!vP+!vu$!zb%!vX/!#3D%!'a^'i2n2Hr!sB$np+03X!:$Q-!s$/!&Wj,`O2ei2o3DJ!$&E$oi2p3Stk!t~$pi2q2N!%?L$q!&IpBi2r2Z!%A+$r!sREs2Z!%Cr$s!sREt2Z!%Ak$t!:&N1!sR6u2Z!#C}$u!sREv2Z!#Aj$v!sREw2Z!$#=$w!sREx2Z!$&M$x!sREy2Z!#6\$y!sREz2Z!wR%z!sRE{2G!s~%{!sRE|2G!s~%|!sR=!yI,!'ER%=!#=y,!:p?'Q!:mG$4J!#95%+02lf1f<!s~%!#9>%!:WR'I!st$!sW&3SBDeQBD!t%/!:v%&!t/-3E!t#/;!t#A!:vi-SBEeQBE!t,-!%EC'!t,-2g!t,/:!t,@!&/L-3SBFeQBF!t,/k!t,6o!t,/9!t,A!&3E,3SBGeQBG!t,/x!t,6{!t,/8!t,A!$^w5BHeQBH!wH/w!t36t!t3/7!wHA!&2?,3SBIeQBI!t,-4K!yR2!:z6$!yR06!t/@!:zg%SBJeQBJefh!:zq&5[!zi%3eg02`cp+0!#5j$0p!:-N&kp+02hQ1lQ2L!#F651l!#F6'!sI$O2SB!&DT4!sL'B!&DT6!sC-!#F6C!so/!#F6$B!&DT?!t&/!#F6,B!&DT<!sX/!#F6$B!&DT6!sM/!#F6%!&DT0!sG-!#F6&P!#Ed/!&QM$!+Sx'L!#F6%QO2!sM4jO3Q!s?+!'o$Il!#F022L!#F0=!s_1w!te0!&c8+!s$%SBRO2SBSO2SBTO2SBUO2SBVO2SBWO2SBXO2SBY!#Ev+YQ4TQBLQBX!s8'W!s8$MQBV!s8'U!s8$NQBT!s/$OQBSQ51QBPQBR!#f=D!#RH\!5IBH!#Ro%LQ5P!+,5%P!#A=+!#g-:BP!#kB'!#G@5f2O6Q!;+^$!:hJ%2i!;+d+!'W^&!$k2$0!#448ZQ!$k|-1!$k|F1!$dr<O2SB[Q1jQBZQB[!'$T$!sZ$!&?>63!tI04!tIG4!tI?!su05!$g@=B\!sx,5!sx=SB]!v],4!u7;B\QB]O2!''8&!sT%7!uCG!$hZ>B^Q5h!ss+!vZC8!uc?_QB^O2g02b?SB`p!'lU&!s|6!wo$f5O6Q5hQ!s^$Q4NQ!sZ%9!t6:p+033f2f0O!#aN&mQ3?!s[2!u]3!s[%1!s[/!:I0$}2!$F{%}i2~2A!#3`$~!#A`'!#F4:302A1pB0130!sR=Q4OeOPi318bm_awin!sd$31i327bm_inv!s7%2i336bm_rt!s6%3i34!sY$rrs!s8%4i35:bm_map_c!s:&5i369!s:&!:K8$36i37!s9'W!s9%7i38!s9'S!s9%8i39!s9'Z!s9%9i3:!s9'N!s9%:i3;!s9'f!s9%;i3<6bm_sh!s6%<i3=6bm_fr!s6%=i3>8bm_tab!tr&>i3?6bm_z!s6&?i3@!uq%!<sA$3@i3A7bm_ctx!s7%Ai3B9!sH$rng!s9%Bi3C7bm_pu!v>&Ci3D8bm_nex!s8&Di3E6!s\$!s6%Ei3F7bm_!w:+Fi3G:!s7%dow!s:%Gi3H9bm_whave!s9%Hi3I!s9$siz!s9&Ii3J8bm_las!t;&Ji3K8bm_mod!sJ&Ki3L7bm_rod!s7%LfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!8IH'Li3M!xz$odi3N7!t5&i3O7!tR&i3P8!tp'i3Q8!u7'i3R9!uW+i3S6!s3%i3T5!v7$i3U7!vR&i3V6!vn%i3W8!w3'i3X6!wP%i3Y!vk%pi3Z5!x,$i3[7!xH&i3\5!xc$i3]5!x|$i3^8!y@'i3_!s2'Ni3`!s2'Zi3a!s2'Si3b!s2'Wi3c!s2'Ci3d!z0'csi3e7!{j&i3f5!|,$i3g!tg%vi3h7!|c&n4!}'$!}2&L113M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_13`13a13b13c13d13e13f13g13hi3i5Sarrs!xL$ii3j5Stab!s5%j!~`'1!#34;k4Sw!9yx$3k!#NpC3l3Swp!sS$l!sSEm3Swh!sS$m!sSEn3Sw!u'%n!sSEo5Slast!sU$o!sUEp5Smode!sU$p!sU=!;|<6!<I`$p+01_!;qV$]p+01[O4ei3q3Fa2!s{$qi3r3Fa!#6u$!#W'?2!t_$s4CNF3!sT$si3t4CNF!so%t!#8,Du4CNF!t8%u!t8C!sZ$?i3v3CN!t=%v!t/Ew3CN!t\%w!sSEx3C!#ZF$3!#Vr?!um%y3CI!tU%yi3z3CI!t5%z!t5E{3CI!t5%{!v|E|3CW!t5%|i3}3CW!t5%}!t5E~3CW!t5%~!t5D403CC!t5$40i413CC!t5$41!t5D423CC!t5$42!t5E33CS!t5%3i443CS!t5%4!t5E53CS!t5%5!wbD463C!#\'$46i473C!#[d$47!t5E83C!#[e$48!uDE94Csp4!sT$9i4:4Csp!tD%:!t7E;4Cs!+Mt$4;!sTE<4Cs!8lU$4!#[M%!+f3'!tf6=2Ch!sR$=i4>2Cs!s2$>i4?2Cc!s2$?i4@2Ct!s2$@i4A4Cmsg!s4$Ai4B4Cinp!s4$Bi4C4Cs!%}J$4Ci4D3Cn8!s3$Di4E4Hrn!s]%Ei4F3C!#6y$4Fi4G3Cnx!s3$Gi4H4Cpu!t;%Hi4I2SF!s2$Ii4J4Hs!#dT$4Ji4K2DJ!s2$Ki4L4Hinv!s4$Li4M2H!~]$4Mi4N2HA!s2$Ni4O2HM!s2$Oi4P1C!s1$Pi4Q1!t0%Qi4R2M'!s2$Ri4S1!sS%Si4T3I0!s>%Ti4U2I!w/$4Ui4V2o!s>%Vi4W2i!s2%Wi4X2w!s2%Xi4Y1b!s1$Yo").
Qed.

  (** the core: a change that misses every range IBMEM reads but `next`'s slot, the ctx's in_n / served cells, the
      state block and the window; a new walk state w' (any model state, the same put) and in() state i', with the
      state block / window (ib_sfields), the input facts and in()'s cells stated for them; the callees' stack's
      shadow given anew *)
  Lemma ibmem_gen3 : forall (b : ibst) (w' : iw) (i' : ZArmsGen.ib_inst) (I0 I0' : Z) (M M' : word -> option byte)
                            (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ib_rd_sw a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' (bc_CSP v) IB_CSTK ->
    ib_sfields (w_s w') M' -> (exists p0, cell s6a_segs M' (FA + 296) 8 p0) ->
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
    ltac2:(KReplay.run1z (kr_t_IbMem6a ()) [] "#&ehp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g001Bg002WS10g0052S11Q11g005PS12g0063S13g006QS14Q!s%1g0076S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g007[Q12Q13Q17!sY%=O1S1>pB1000S1?Q1?g008=g009Bp,1vO1g00:WS1@p,1vf8f5f3O4g00;lf2f4f3O3Q!t$$=3S1Ag00=LS1BQ1>f6f0!sc$=fS1CQ!t7%DO3O1Q1AQ!sI'1O1Q!s<%!tQ%i201xpB1120g00>Hg00?KS1Ef5O2Q!v7&2cYS1Ff1f0O2g00B>S1Gf8f2f1O3!sl'11n!sl$1i221a!s1$2g00CHQ1Ef7g00DX!uT+El!uG$GAg00Haf=O1f8!t$$J5S1H!tD'0JOS1IQ1Ef:g00KQS1Jg00Kng00MAS1K!su%O1S1Lg00NTS1M!wl/O2S1N!s4$NQ!wn%OO1!s$-2S1Pg00OWS1QQ!s%7g00P6S1R!sX'S1S!s1,Tf0O5i232p0pB0123O2Q!t{&Q!tv$PU!tn%Q1MQ!y-%UO2S1VQ1TQ1Jf<g00QhS1Wg00S@S1Xf?!td%O5g00TTS1YQ1Ef;Q1Jf=Q1WQ1Xf@!sH%!sx$5O1!tt$R!vo$UWS1Z!sI+!v\%VoS1[!s1%XAg00YZfA!sD%J!sv&!s5$S1\f0O2O3i241j!uB$4O7g00ZnS1]g00[IS1^g00[eS1_Q!t5%!s`&`!w{$\CS1a!yv$1Q1`Q1_O3Q1aQ1]Q!s^$\]S1b!v&'Jf>Q1\O2S1cO2Q1^!t[$cQ1`O2S1d!s4$b!y=+^1!xQ&2S1eO2O2!sz+_DS1f!sz'!sp'!se%f!se+`XS1g!sh,hO2!s$'!wp&=!wp%alS1i!ws-!~,$jO2S1kQ1Sg00c?S1l!vh%dQS1mg00dnS1ng00eNS1oQ11O1fAO3O2O5!t&&>!t[$!s}/4!zJ'5!yZ'p!tg%qQ1SQ1n!t/%enS1r!s4$!s}&BO3!x_,_n010!s#$20000O5!w=$nQ!sY1CO3g00fKO3!vO$!w_%l!s+$m!sN/DO3S1sO2Q!vE+3Q!z5%@!vf+!z'3!sR+Q!ys'fkQ1s!zx$7O2!~l%Q!}{'!v'&A!w/%hAS1t!v04pO1S1u!v0%vO2Q!|i'52ma!zM$5O2g017Sp,1vf?!xt$g0112S1wQ1_!w'+O2S1x!ug$w!wB1vO2S1yg011NS1z!tH'!#7g%{!s6$N!s%1!sB&|!wo'}!t+%~O2S20!vo%g011k!t3-jO2!{`$S21O2S2!zk'xQ22Q!#7p$g012KS23Q10g003cS24fHfGg01\PS25Q10Q24fIO3O5fEfCO4f0!sf']Q20Q21!so&Q!sj$Q24fLfKQ!s`+M!s`$IfG!s`$!sW$g02e7!vU$PfMfKfGO5!td$!w[$K!u4-T!x^+!sH2k!zZ$!yR5g01[AS26!tJ&PO3S27!{g'!sf-!{B,!zb1Q27!{>B!sk-!|W28O1S28O2S29Q1Tg00iTS2:!v#,!t[$;!uA4!sl2uO1S2<O2S2=!sl%jbS2>Q!s_BUO2S2?!~u%l0S2@!sW+!t5:4!~W-!z4'!s$'S2AO2S2B!tN%m@S2C!su&!#4Y+!y^&!t+$L!wxDL!wx=Q!ws+QO3S2D!ws3L!ws?D!wsJLQ!wZ$Q!wU/!t=$E!tv3!w<$Q2>Q!sA6?Q1SQ2@!sA+!s>'B!sY$C!s>&!v@/!{~2QfP!tN,R!{~$NfL!|`%!ss$N!vhDO!vhGTO3S2F!vh3O!vh?F!vhJO!vh6!t=$G!tv3!vh,!sA5!vh+G!vh-O!vh-G!vh3!sc'P!uvGUO3S2H!uv3P!uv?H!uvJP!uv6!t=$I!u[1P!uv-!sA5!uv+I!uv-P!uv-I!uv/!y^4UfT!tL,V!y^$RfP!y^-R!vDGWO3!vA3S!vA?!s^'XO3!vKJS!vK6XO3S2J!v01S!vK-!sA5!vK+J!vK-S!vK-J!vK1!sa'T!uCGY!uCLT!uC6YO3S2K!u$1T!uC-!sA5!uC+K!uC-T!uC-K!uC,!xf4YfX!tJ,Z!xf$VfT!xf-V!uiG[!uiLW!ui6\O3S2L!uN1W!ui-!sA5!ui+L!ui-W!ui-L!ui/!s_'X!tJ6]O3S2M!t/1X!tJ-!sA5!tJ+M!tJ-X!tJ-M!tJ'!w34]f\!tH,^!w3$ZfX!w3-Z!tp6_O3!tR1[!tm-!sK'`O3S2N!sN4!tz+N!tz-[!tz-N!tz,!s]'\!t,6aO3S2O!t,1\!t,-O!t,-\!t,-!s>$!v#6af`!t',b!v#$^f\!v#-^!tS6c!v#3_!tP-!sK'dO3S2P!t]-_!t]-P!t]'!sh'`!sh6eO3S2Q!sh-`!sh-!s>&!uE2efd!sf,f!uE$bf`!uE-b!t66g!uE'!sH$c!t3-!sH'h!sH'!#RE%@_!#W>$S2Rf_f2f1g02]6S2SQ1^Q!#Qg'k!#BN$TO2S2UQ!#Qe'2T!#Qe0Q!#Q`-h!#S,%!sb$O2S2VO!#Qi&2VQ!sr%WQ!#QP-!#ML+!sR'2WQ!#Q/+!t5$a!t;-Lf2!sy'f2f!t2$XQ1P!sw/JQ1L!#Dw0!#Dz$!#Wr22Y!sr'2X!s\7N!#Fp%Z!sZ/[!~k-!t:>p!t:3\!t:/!#Y~&!uY'g01i\S2]!u^-JQ!#O^54Q!#Mw&!s{%^!u72!sX/:O1S2_O2S2`!vg'!t/&!t2+!#CV%!sk/k!uS-29!s@/y!wW,!tw0f!sk5h!x$+!y70!sI/e!sI2_!sC/!vm2!s%>!#]C'NQ!wm-!s$>S2a!tH/BQ11f2g01j9S2bO3!s8&1Q1jO3S2c!sP6kIS2dO3Q!sC+!#Tf'!s/+]g01lYg01m0!s9%O2g01mP!s3%!}2$4g01n0O3S2e!t,$wQ1_!}I%f!t=,4g01oQS2gf1!#Vg$!s<$3g020cS2hg021C!~$%O1S2iO3!wi%i263lenpB0126O2i271P!s3$7!xI&!uB%Q2gQ1VO1S2j!uo/!#<j$!sr'!s$7Q!~m/!#32$l!vz%k!~y>i!~y&!sQ$O2S2lO!~y+lQ2kO2S2m!~y;!sR&2m!~y-g02]SS2n!~~34!s~'f4f3O2S2o!~~12Y!sI'2oQ!~-22\!sB-!}]1S2p!{b32^!sp/!|u$S2q!|x?!t'-!|x$S2rQ2]O!|d=!sW-!|d;!sI-!|d5!tn-!{_54Q!{Z-3!{Z&s!sK5!{U$!s>'!{U6Q!{'%!zy/6Q!zt25Q!z_,!zX'!zS54Q!zK-3!zK=S2t!s1,u!v\$!wd-!wJ22r!wv'9!vK/!#5#&!sq,O2Q2pQ2n!{A0n!{A%v!#]A%wQ!{D8k!{D&n!{D'xO!{D+xQ2vO2S2y!{D;!sR&2y!{D+S2z!yW'!{@-5!sz'f5f4O2S2{!{@4!sI&2{!{@6!sB,!#9w3!{=3!sm-!#94C!s}-!#941!s@-!#94B!sQ-!{N;!sI-!{N5!u#-!{N55!{N/4!{N&|!sK5!{N$!s>'!{NI7!{N36!{NH5!{N/4!#6sFS2}Q2wQ!#5E%!y$'6O!y$'6f5O2S2~!y$4!sI&2~!y$+S30!y',!sE,!y'/S31!x[&30Q31O!y:7!t#-!#5Q$3!y=@!t7-!#5Q$33!y@,!sC-!y@C!sQ-!y@;!sI-!y@5!u,-!y@56!y@/5!y@%34!sK5dO3Q!s>+!y@I8!y@37!y@H6!y@/5!#5h=3!#]&,S36Q30!yC$!y@'!s{$!y@$7f6O2S37!y@&S38!yC,!sL&37!yC&S39!x<'aQ38Q39O!#3W,7O2S3:!sW&!yU,S3;O!#3]8!t,-!yI&<!yI?!sU,!yI'=!yI,!sC-!yIC!sQ-!yI;!sI-!yI5!u,-!yI57!yI/6!yI&>!sK5!yI$!s>'!yII9!yI38!yIH7!yI/6!yI??!s3/@Q38Q!#Oj%Lf8O2S3A!s3$Jf8!xY%B!yI$S3C!y&,1]Q3AQ3C!y,,Y!sa%D!vP$B!y^$S3EO!#4B,\f8!vo&B!yL0FO!yL9!sv$G!sv'`O2S3HO!#3r?!t--!yO&I!yO,!sC-!yOC!sQ-!yO;!sI-!yO5!sC,!yO68!yO/7!yO&J!sK5!yO$!s>'!yOI:!yO39!yOH8!yO/7!yO?K!s3/LQ!y?+!v|$S3M!y?&Ng022PS3O!wm1Lf:O2S3P!s[&:f9O2S3Q!s[&RO2S3S!ye,!sR$T!vf$Q!ye&UO2S3VO2S3W!yk,:!w3&Q!#:h1XO2S3Y!yn6!t#$Z!t#'!yn$!t+$\!yq?!t4-!yq&]!yq,!sC-!yqC!sQ-!yq;!sI-!yq5!sC,!yq6:!yq/9!yq&^!sK5!yq$^!yqP<!yq3;!yqH:!yq/9!yq;S3_O2S3!#8j%aO2S3bO2S3cQ3OQ3WQ3X!s/$SQ3Vg02@CS3dQ3PQ3R!#SZ$O3O3O3i282H3!tQ$8i292H1!s2$9!$%Y$:2H!tm%:Q39Q2SQ3DQ3EQ3LQ!#4a%M!yz&e!t9$YQ!tK-g01iBS3f!tP%Q3dQ3TQ3U!tK/!tE%!t?,!t9%f0O6!s:%Q31!tC$:Q3;Q3@!s/$FQ!|/59O2Q3NO!#6T,!s8$!xv$S3g!{\,!|I$h!u0&!#6L-iO2S3jO2S3k!{b69!yU&M!{_&lO!#6O?!sU,!{\'m!{\,!sC-!{\C!sQ-!{\;!sI-!{\5!u,-!{\59!{\/8!{\&n!sK5!{\$n!{\P;!{\3:!{\H9!{\/8!#6O>o!s1,pQ3fQ3gQ3j!yx$hQ3i!yx,!yv-:!yv+9f1O6i2;1H!s5$;Q2zQ2n!#I1$Q!#D92!#Qk,m!#Qk%!#c3$2S3q!v}%1JQ3q!#R]%!sB+r!wV&S3s!xD2Q!s^'3r!xE&S3t!{C$s!#?6&!tC-n!tC&q!t#'uO2S3v!tF'u!tF&!sE+w!tF$S3x!}Z$!sN'1Jfo!so&r!sP'y!sa&!s7+z!sa&{!v+$!}j$1a!~2%O2S3|Q3S!#A#+;O2S3}!t,%f;!#8k$!#Md$S40!{|'!y_$3}Q40O!}Q-;O2S41!ux$!#M|$S4!{m&!}\';!v?&~!#T%D!ss$3!ss'`O2S44O!}S@!sX$5!t-'kO2S46O2S47!s{'9!tN/!}YC!sQ-!x:%48!}\6!sL-!}\5!sC,!}\6;!}\/:!}\%49!sK5dO3Q!s>+!}\I=!}\3<!}\H;!}\/:!}\9S4:!s,%;!s:/<Q!yH+<!wM%=!yH&>!#7z5=O2S4?!sV&=f<O2S4@!sV&AO2S4B!yi,!sR$CQ1^Q4@!yi&DO2S4EO2S4F!yo,=!w1%4@!#A'04GO2S4H!yu6!t#$I!t#'!yu$JO2S4K!yx?!s[$L!t7'!yx$MO2S4N!yx,!tW-!yx$S4OO2S4P!y~<!sW-hO2S4QO!#8\6!tH$R!sO'eO2S4S!z+2!so,!z+%S4T!yb0=!z//<!z/&U!z/2=!z/&U!z/P?!z/3>!z/H=!z//<!z/5S4V!s/'WO2S4XO2S4YO2S4ZO2S4!x|$\Q3OQ4FQ4G!s/$BQ4EQ3dQ4?Q4A!#AD0<2H4!tR$<!#?}2Q3VQ2SQ41Q42Q4<Q!#4r$4=!z/&]!t$$HQ!t:0f!t:-CQ4D!#A33!t44f3O6S4^!#:X,;!tQ/t!#7%&!#9D'uO2S4_Q1^Q3w!y3&`Q3LQ!s:&z!s:&aQ!s{;f1!#BM@!#;S43yO2Q3{O2S4b!zg2!sB%4aO2S4cQ1aQ3kQ3pO2S4dQ4b!#;#5p!#:6%s!#9}%4!zt$f!sM$JQ4e!#:D%!sE+g!{>$Q3|Q!sK+1Jfq!sl&t!sM%!s[&!s4&S4h!s[&!#3k3<O2Q4>O!#:<,!s8$]!ye%i!s='\!#4,$j!x_&!#Dg,4!~=$lO2S4m!#3F5<!||&=!#3C%!#A~%!#3@:!sU,!#3=$oO2S4p!su'9!sF/!#:7B!u#$q!sT'!xq$r!#3:7!sz-!#@@$4s!#37/!u9-!#:=4<!#34-;!#34%t!sK5dO3Q!s>+!#34H>!#342=!#34G<!#34-;!#:=6S4u!s/'v!s:,w!}c$iQ4l!}c$jQ4kf4f3!}c%S4x!}d-!|J,9Q4c!}G3!{#%y!vR$g!w@$!zk$!s7%h!s7%!su;f3!}A&!#F27!sT&!s0':Q2uQ2nQ2wQ2zQ!#ig'!x|%!#h+133!#v7$!#c}&S4zQ36Q2]g02IKS4{Q3@f0!vn&9Q4!#G8$!#bM03=!sj&?!sh%|Q3@Q3<Q2SQ3GQ3HQ3L!s/$lQ3f!#Oq&fQ2]Q3bQ3OQ3\Q3aQ3dQ3ZQ3[!#OlDQ4|!uE,1aQ3I!tM&KO2S4}Q3LQ2]Q4{Q4d!u0/}!#lc%3m!sU$S4~Q3oQ4dQ4~!uJ$]!t`$|!s/$SQ45Q46Q4<!s/$o!xq$!#7h$!u/$4[!s8$KQ4Z!s8'YQ3OQ4PQ4X!s/$NQ4O!yF$LQ4M!uJ/!uP4!x:-!u-'<!u-,S50!#RT':Q3o!up&3_Q3|Q50Q3_Q2nQ48Q4:!t|$8!u3$qQ4rQ1aQ4mQ4wO2S51!s:$QQ3fQ!#5?1>!}|%1Jf>f=O2S52!#oa3!sI&52!#uc5!sB,!#}}153Q!#5L4!sp-!#WC$54Q!#5L=>O2S55!t-'kO2S56!tK,9!tK/!#5L%S57Q!#5O:!st$8!sW'hO2S59O2S5:Q!#5R4!t$-eO2S5;!#5x/_!sr%<!uB'aO2S5=!#531>!#5X-=!#5X$5!s^$?!sN3dO3Q5!#iJP@!#5[2?!#5[G>!#5[-=!#5[2S5@!s/'AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5G!{\&5FQ3fQ54Q5E!s8'D!s8$7Q5C!s8'BQ3OQ5:Q5AQ3dQ58Q59!{w5!~K=:!{G$sQ4uQ51Q4s!{G$RQ4S!{G$HQ4\O2S5HQ4RQ5;!{G6?!{G+?!w}%I!{G4!sI&5I!{G6!sB,!{G3J!{G6!sp-!{G&!#J/?!t'-!{D$L!{D/!sC-!{D+M!{D<?O2S5N!sW'!{D$OO2S5P!{D6!sR$Q!sR'!{G$RO2S5S!{J0!uB-!{G$T!{G2?!{G$S5U!yr+!{J%V!sN5!{G$VO2S5W!{JNA!{J3@!{JH?!{J/>!{J1S5X!vi'YO2S5ZO2S5[O2S5!y\$]O2S5^O2S5_O2S5`!{%'_!{;$KQ5^!s8']!s8$MQ5!#8a&5[!s8$PQ5Z!{V$SQ5Y!{V$QQ5R!{V7!#8S;4u!{X$TQ4VQ5HQ4TQ2SQ5<Q5=Q1aQ53Q5GO2S5a!s:$T!{X6@!{X+@!xY%b!{X4!sI&5b!{X6!sB,!{X3c!{X6!sp-!{X&d!{X?@O2S5e!t-'!{[$fO2S5!#ea'9!tN/!#Ra$5!{4$i!{a<!sW-!sP$jO2S5k!{^6!tK$l!sR'!{^$mO2S5!$+;-_!sL%o!uK'!{a$pO2S5q!{<0@!#8,-?!{a&r!{a2@!{a$S5sQ!sA+!{aIB!{a3A!{a>S5t!tA0j!tf/!{d,S5!#F]&5vO2S5wO2S5xO2S5yO2S5zO2S5{O2S5|O2S5}O2S5~!{C'}!{C$dQ5|!s8'{!s8$iQ5z!s8'y!s8$kQ5x!s/$nQ5w!{p$qQ5v!{p$oQ5p!{p9!#8L<VQ2nQ5?Q5@Q5aQ5?!{r$UQ5V!{r$JQ5`O2S60!s:$r!{r6A!{r+A!xG$61!{r4!sI&61!{r6!sB,!{r262!{r6!sp-!{r%63!{r?!t'-!$7X1!s@-!#8I&64!{f<AO2S65!sW'hO2S66O2S67!{i6!t$-eO2S68O2S69!{f0!su$:!u?'aO2S6;O2S6<!{A0A!#8L$6=!z6+!{i$6>O2S6?!sQ3dO3Q!sA%@!{lNC!{l3B!{l?6A!tA0!t\$B!tl,!{o'S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6O!{T&6NQ3fQ63Q6M!s8'L!s8$4Q6K!s8'J!s8$7Q6I!s/$9Q6H!s/$<Q6GQ3OQ6?Q6FQ3dQ6=Q6>!|%;!#8w;5@!|'$WQ5XQ60Q5W!|'$sQ5r!|'$cQ5~O2S6PQ5sQ6>!|'6B!|'+B!xd%Q!|'4!sI&6Q!|'6!sB,!|'3R!|'6!sp-!|'&S!|'?!t'-!|'2!s@-!|'+T!|'<!sT-!#kN$6U!{}6BO2S6V!sO'!|$$WO2S6X!|$0!u9-!{}$YO2S6Z!{R0B!{}&[!zG+!{}%\O2S6]!sQ3dO3S6^Q!sD%_!|$ND!|$3C!#AQGB!#8k-A!{z/!wY&!uM$bO2S6cO2S6dO2S6!v+$fO2S6gO2S6hO2S6iO2S6jO2S6k!{S'j!{A$SQ6i!s8'h!s8$TQ6g!s8'f!s8$UQ6e!s/$XQ6d!s/$ZQ6c!s/$]Q6b!|$$_Q6a!|$$^Q6\!|$=!#9/;5X!|&$tQ5uQ6PQ5t!t,$2Q!}wof!}w'fQ6@Q6E!u/$AQ6Df0!tz9!t|&9Q5uQ2SQ6BQ6CQ1a!tf%O2S6l!s:$`Q!}a5C!}a+C!zk%m!}a4!sI&6m!}a6!sB,!}a3n!}a6!sp-!y-&o!}a?!t'-!}a2!s@-!}a+p!}a<!sT-!}a&q!}a6!sL-!#bu$6r!}[0CO2S6s!u6'!{7$tO2S6u!}30C!#CE-B!}[&vO2S6w!sN3!}[$xQ!sD%y!}[NE!}[3D!#:]?z!tD0!t_${!to,!}a,|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79!{@&78!zt$oQ77!s8'6!s8$pQ75!s8'4!s8$qQ73!s/$rQ72!s/$uQ71!s/$wQ70!s/$yQ6~!s/$zQ6}!}m${Q6|!}m?!$&a;!#^''!$1c+!s:t!#da'!$'h%2]Q!#c}&Q2nQ3sQ!$&W-3vQ!$%l'3{Q4{Q3|f!w,$:!u:-!#qC44_Q!#q#'4aQ!sT;!#pt,!#e4%!tM@2nQ!$;`13]!#d-%!}b%7;Q3|Q3\!tQ$3Q44Q4<!s/$nQ!#cL5O!#cL&dQ4IQ4J!#t6DQ7;!#eU/47!tM%4;O2S7<Q4<!t&${Q51!#eU,7<!#eU%4p!#eU$7=Q4vQ51Q7=Q2nQ4NQ2]Q5H!s/$SQ55Q56Q5a!s/$LQ3f!#@]$Q!#KU>O!#KU&OQ5gQ5hQ3dQ5eQ5f!#eU9<!y-+!#eU05a!#eU,7>!#eU,4v!yD'WQ5HQ7>Q4WQ2n!#]s%5aQ5:!u3$NQ5OQ60!s/$!#;]$!#9oUO!#9o&dQ65Q66!#^r;!wh55A!td$SQ5Y!tU$S!td$lQ5mQ6PQ5lQ6!~]%RQ!#=U\O!#=U&dQ6VQ6W!#X1=!w/55Y!to$qQ5v!t`$qQ2SQ6:Q6;Q6l!s/$Y!t9$nQ!#4`eO!#4`&dQ6sQ6t!#Q9?!vk6!xc$!#>$$6lQ6?!tz$[Q6!}<$!vb$O2S7?!s:$vQ!#=Q4D!#=Q'DfCO2S7@!#=Q3!sI&7@!#=Q5!sB,!#=Q17AQ!#=Q4!sp-!~m&BQ!#=Q=!t'-!#=Q1!s@-!#=Q&7CQ!#=Q:!sT-!#=Q$7DQ!#=Q4!sL-!#=Q$7E!sL-_!u3/!$,Y$7FQ!#<{-D!#H'$7G!#;m'1jO3S7HO2S7I!sQ3dO3Q!sA%JQ!#=KLF!#=K2E!#=K>7K!tA0!t\$L!tl,!#=K'7MO2S7NO2S7OO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7Y!{E'XQ3fQ7BQ7W!s8'V!s8$CQ7U!s8'T!s8$DQ7S!s/$EQ7R!s/$FQ7QQ3OQ7IQ7PQ3dQ7GQ7H!#Q&A!}p56F!{t$_Q6aQ7?Q6_!{t$xQ6v!{t$nQ79O2S7ZQ6xQ7H!{t6E!{t+EfDO2S7[!{t4!sI&7[!{t6!sB,!$=XC!sm-!{q&!$P`?!t$-!{q2!s@-!{q+]!{q<!sT-!{q&^!{q6!sL-!{q&_!{q0!u3-!{q&`!{F0E!#F>-D!{n&aO2S7b!sN3dO3S7cQ!sD%d!{qNG!{q3F!#PsGE!#Ps-D!{k/!u`&fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7oO2!{A'o!{/$\Q7n!s8'm!s8$]Q7l!s8'k!s8$^Q7j!s/$_Q7i!s/$`Q7h!s/$bQ7g!{n$dQ7f!{n$cQ7a!#PpC!#8f46a!{p$zQ6}Q7ZQ6z!t,$AQ!}eof!}e'fQ7JQ7O!u/$KQ7N!#PpC6}Q2SQ7LQ7MQ1a!tf%O2!s7$eQ!}L5F!}L+FfEO2S7p!}L4!sI&7p!}L6!sB,!}LD!sm-!}L&!$}@?!t$-!}L2!s@-!}L+r!}L<!sT-!}L&s!}L6!sL-!zj&t!}L0!u3-!}L&!#Pd0F!}L/E!}L&vO2S7w!sN3dO3Q!sA%x!}INH!}I3G!#:<?y!tA0!t\$z!tl,!}O,{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87!}R+87!zb$qQ86!s8'5!s8$rQ84!s8'3!s8$sQ8!s\$7tQ81!s/$uQ80!s/$wQ7~!s/$xQ7}!s/$yQ7|!}[$zQ7{!#P^E!#:O3!#P^}3O6S8!#O5$!#OiI!sT;!#Oi+!$746f2!sD'i2=2H!%k;$=fYO5Q1F!%<'$e!uu&;!s+$!$_O$!%o%%Q2RQ1Gfe!%nq-!%nl$!%ng&2fKfjfifh!%?P+jO3S89fgfffefdfcfbfaf`f_f^f0f\f[fZfYfXfWfVfUfTfSg02@^S8:Q1Efc!%A5$!%F6&89O1f`f]Q29Q2hQ1TO1S8!$'-5Q2!$\C%1JQ29Q8;O2S8<!#442!sL+8<!#454!sC/!#46B!so0!#47$8=!#47=!t&0!$_b$8>!#4;'!sD0!#zS$8?O2S8@!#4?:!sX0!$_j9!sJ0!$U53!u80!$Aw3!tc$!#4:'Q8!$Ay%8A!sM6dO3Q!s?+!#46G!s]$!#47/Q8!$hO$S8BO!#>^@!sb$j!th0!#47'8C!sc%!s$,S8DO2S8EO2S8FO2S8G!#3z+GQ3fQ8=Q8F!s8'EQ3OQ8@Q8D!sA$>Q8?!%wl$2jS8Hg023JS8IO1Q1oQ8IO1g0246Q11f1O2S8Jg024TS8K!%ff%27`S8Lg025VS8M!s;'6AS8Ng026`S8OQ8Og027@S8Pg028DS8QQ!sQ&Q8NQ!sG$Q!sB%hS8R!t[%<GS8S!s1%:]!w%$5O2S8Tg029SS8U!vC$8O2O3S8Vg02:6S8WQ8VO4g02;@S8XO7Q!t79Q!t2$Q!t,$Q8VQ!ss%1jO2S8YO3S8ZQ8W!sE'T!sE'v!t:%[O4Q8XO7O7g02<j!t-,PO2S8\g02=Lf0f2g02>>Q1ng02>XS8]O2!x:$ng02?8f0f2O2Q8]O3dg02?d!t0$_f1O3O4S8^i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x!#5%$A!zN&!#@8$0!vC$S8_Q8_O!#3A&8_!ud$!sF%1vO2S8!~<$pB112Af0!~/+O1S8ai2B7__arith!t=$BQ8?e!#9M0!vH$HQ!yL/Q8JQ!y;,52S8b!wR9!wi@!wA%_O2S8cg02;`S8dQ8T!wJ&S8eQ1CQ8OO1!snBcQ!y3&!x&%8Q8\Q8^!v}%!vq%!vh%!v`,2!$R>$_Q1Jf!z$%S8fO2!#8j,!vG/f!xl$g!v>&!v+@Q!v#X[Q8dg02AjS8h!v8-{O2S8iQ13Q1}O!yT$!v7&j!v7J!{Q%!sy%iQ1;O3S8k!vEN1wQ8`Q1~O2S8l!yu'f!yu&zQ1{Q2!x+$m!vY=LO2S8n!vY'^Q8<Q8mO2ef:O<Q!#;u/!%X+&!#;u+=Q!#;m8=!{R+!sI$O2S8!%G@3!sL+8!%GA5!sC/!#;mD!so-!#;m%p!#;m?!t&-!#;m%q!#;m,!sD-!#;m%rO2S8s!#;m<!sX-!#;m;!sJ-!#;m5!u8-!#;m5!$bu%!#;_4=!#;_X!$is,!#;QE!$ba%!#;>6tO2S8uO2S8vO2S8w!#;>+wQ3fQ8pQ8v!s8'uQ3OQ8sQ8t!sA$qQ8r!}`CL!}`VV!#9352<!#93$x!|h&!#:7GxQ!#:+$y!sw$!#9n+!}KF!xE$8_!#8O%<O2S8zO!#8L'z!}U%!#8B-Q8a!#8&&r!#8&O!#4|;!#7@Px!#7@\!uT${!#3e0Q!#71a!#6<J!wa%!#6-N!#5{+{!wL&!#5p1Q!#5a/o!#5a%6!#5a2!%dH&!#5a+?Q2hQ1SO1S8|!#5i6!$Na'Q2?Q8|O2S8}!#5i4!sL&8}!#5i6!sC,!#5iD!so-!#5i%~!#5i?!t&-!#5i$90!#5i,!sD-!#5i$91O2S92!#5i<!sX-!#5i;!sJ-!#5i5!u8-!#5i5?!#JX/|!#JX$93!sM6dO3Q!s?+!#5wI!$qc2Q8|!#b5F!s_$j!te0!%'M;94O2S95O2S96O2S9!#WN+97Q3fQ8~Q9!#WN&95Q3OQ92Q94Q3fQ90Q91Q!#6:~!#6:,1UO2O3S98!#6:M98!sc'M!&Bz$99!sk%:!#6Ja1UO2S9!$~r%1JQ9;Q99!#6J;91!#6J~!#6J9!vG+!#6JT!uT%<!#6J~!#6J;!wa&!#6JW9<!wL&!#6J?}!#6J%2!#6J2!%sJ&!#6J+B!#E,9!$CR'!sI%O2S9=!#6B4!sL&9=!#6B6!sC,!#6BD!so-!#6B$9>!#6B?!t&-!#6B%?!#6B,!sD-!#6B%@O2S9A!#6B<!sX-!#6B;!sJ-!#6B5!u8-!#6B5B!#E,:B!#E,XB!#E,OB!#E,;9BO2S9CO2S9DO2S9E!#5q+EQ3fQ9>Q9D!s8'CQ3OQ9AQ9B!sA$?Q9@Q!#5q~!#5q,2A!#5+$F!#5qNF!#E,$9G!#E,bAO2S9HO!#5a'H!#E,>9@!#5a~!#5a:F!#E,\!uT$I!#5a~!#5a<G!#5a]I!#E,E9=!#5a%1O<OMi2C3DJo!sE$Ci2D3C4!#j]$Di2E3C3!|J%Ef1f0O2n20!&3m&12!s/&!sF$;i2F3C2!%14$F!sS+1!sS;G3C1!#kx$G!sSEH3_!%LH%H!sSEI3_!#ln%I!sSEJ2_!%Dw$J!sR?2122i2K3CC!#mY$Ki2L3CC!v8%L!v8EM3CC!u6%M!sS?2!sS$N4Cmsg!sT$Ni2O4Cinp!s4$Oi2P4Cs1!tE%Pi2Q3Cn!#p6$Qi2R4Hrn!s]%Ri2S3Ci!%{\$Si2T3Cn!%%&$Ti2U4Cput!s4$Ui2V2SF!s2$Vi2W4Hstk!s4$Wi2X2DJ!s2$Xi2Y4Hinv!s4$Yi2Z2HG!s2$Zi2[2HA!s2$[i2\2HM!s2$\i2]1C!s1$]i2^1!t0%^i2_2M'!s2$_i2`1!sS%`i2a3I0!s>%ai2b2I!vV%bi2c2i!s>%ci2d2w!s2%di2e1b!s1$eo").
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
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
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
    ltac2:(KReplay.run1z (kr_t_IbMem6a ()) [] "#'WKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g001Bg002WS10g0052S11Q11g005PS12g0063S13g006QS14Q!s%1g0076S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g007[Q12Q13Q17!sY%=O1S1>pB1000S1?Q1?g008=g009Bp,1vO1g00:WS1@p,1vf8f5f3O4g00;lf2f4f3O3Q!t$$=3S1Ag00=LS1BQ1>f6f0!sc$=fS1CQ!t7%DO3O1Q1AQ!sI'1O1Q!s<%!tQ%i201xpB1120g00>Hg00?KS1Ef5O2Q!v7&2gkS1Ff1f0O2g00B>f8f2f1O3!si'11n!si$1i221a!s1$2g00CHQ1Ef7g00DX!uQ+ElO4Q1Bg02iHS1Gg00HaS1Hf=O1Q1Hg01Z2S1IQ!wb$3cS1Jf>O3O1O3!u9$1g02jhS1Kg00S@S1Lf>O!uI$KQ1LQ!s^$Q1Jf?!sY$1O3g00JOS1MQ1Ef:g00KQS1Ng00PU!t_+NTS1OQ!x&%PO2S1Qg00OWS1RQ!s%7g00P6S1S!x<%T!s,%U!t<$!s1$VQ1Nf<g00QhS1WQ1Lf?!sA$2O5g00TTS1XQ1Ef;Q1Nf=Q!sH%@!sH%Q1OQ15O1!t7$S!tk$UWS1Y!sI+!ze%VoS1Z!s1%XAg00YZfA!sD%N!sv&!s5$S1[f0O2O3i231jpB0123O7g00ZnS1\g00[IS1]g00[eS1^Q!t5%!s`&_!xW$\CS1`!w=%Q1_Q1^O3Q1`Q1\Q!s^$\]S1a!ve%Q1Nf>Q1[O2S1bO2Q1]!t[$bQ1_O2S1c!s4$a!w9+^1!s1%O2S1dO2O2!sz+_DS1e!sz'!sp'!se%e!se+`XS1f!sh,gO2!s$'Q!xX%=Q!xS$alS1h!ss'O!}8$S1iO2S1jQ1Ug00c?S1k!vh%dQS1lg00dnS1mg00eNS1nQ11O1fAO3O2O5!t&&>!t[$!s}/!~u&O2S1o!x-$!vb%p!xA%UQ1m!t1%enS1q!s4$!t#&BO3!xa,^n010!s#$20000O5!w?$mQ!sY1C!{9$fKO3!vQ$!wa%k!s+$l!sN/DO3S1rO2Q!vG+3Q!z7%@!vh+!z,3!sR+Q!yu'fkQ1r!zz$7O2!~K%g013\p,1vf>!w}$g0112S1sQ1^g00hAS1t!w`,u!ts$s!vP$t!vP2!s%'oQ!vT+S!s^$!s/$wO1S1xO1S1yO2S1zg011NS1{!se'!sV&|!s6$o!s%'!se$S1}O1S1~O1S20O2S21O2S22!#3E&11kS23!t^-iO2S24!{D$S25O2S26!zO&uQ26Q!#7-$g012KS27!#3f%GfFg01\PS28!s8&HO3O5fDfBO4f0!sa'\Q22Q25!sj&Q!se+KfJQ!s`+L!s`$HfF!s`$!sW$g00nJ!w'$G!|&'!vb$N!v\4!s%>o!v}-!s2%pO1S29O1S2:!#4^&!s$?S2;g00o]S2<O2Q1P!~r$MAS2=!xP+2>!xP&!s:'Q!w4%?!z\,23!sC,1OQ18O1S2@O2S2A!w:&BQ1]!sJ-{Q!xE3o!xa,!th'CO1S2DO2S2EO2S2FO2S2GO2S2H!vO%2>Q2H!w>4PfO!w>,Q!w>$MfK!w>%!sW%\Q2?Q2G!s`4TfS!s`,U!s`$QfO!s`%!sW%\Q2BQ2F!s`4XfW!s`,Y!s`$UfS!s`%BQ2Fg01Al!uu+O1!vX$!#5d$1CFS2IQ2I!v}-<O2S2J!v>$}O1S2K!w\$Kn!sh-S2L!#67$2LQ2JO2O2S2M!wT-L!x:$S2N!wF&O!vQ&MQ2O!u54]f\!u5,^!u5$ZfX!u5%MQ2Og02l?faf`f_f^f]f\f[fZfYfXfWfVfU!#?%'cY!#>~$fWf2f1Q1`!s%'!{C$2Lf2!#9,&f2f!yZ$PQ1N!t{$O!{;76O1S2QO1S2R!y-/SO2S2T!#9I+!sj7!sg$2Q!{Q1UO2S2V!tT'!tK8!|D,S2WO2S2X!#9k&!t8@1p!t81YO2S2Z!t8-!|^,!st%`g01i\S2[!v>,!#6?2wO1S2\O2S2]!u%1!sL0:O1S2^O2S2_!t$&Q!s{&!s~+!#:f%!sk/j!uJ1!#;1'!}k%`!t>2!#;O029!uZ%aO2S2b!uG+Q!uB0e!tB5g!sO'!sI&a!sI5d!sI2^!v`/;!sC/BQ11f2g01j9S2c!#Dg&f1Q1iO3S2d!sP6kIS2eO3Q!sC&g00J5S2f!z|%Q!s/+1\g01lYg01m0!s9%O2g01mP!s3%!{H$4g01n0O3S2g!t2$sQ1^f0O2S2h!tB,4g01oQS2if1!#FY+f3g020cS2jg021C!|>%O1S2kO3!vi%i243lenpB0124O2i251P!s3$5!wx&!uG%Q2iQ1!|&$l!ut/!#>+$!sr'!s$5!}H33O2S2m!xu%f3f2O2S2nQ2XO2S2o!y9+2Zf3!wO&n!{10S2p!xk6!z^&!sZ-1z!xH0g016AS2q!sN5NQ!s<'!~r74Q1x!|w/!#:>$r!tX%s!{\9!t'-!{\/2`!uI/!{,&S2t!tr/:8S2u!tr8!s<&g01;J!v+'S2v!sj%w!{n6!se-!{n;!sI-!{n5!tz-!{n53Q!{i-2!{i&x!sK5!{d$!s>&!{_7Q!{5%!{'/5Q!z~24Q!zi,!zb'!z]53Q!zU-2!zU;S2y!s51zf0!x3,!zU%2nQ!#8:/2V!v&$2o!s:$2pO2g022PS2{!{>04!vN%1Nf4!{J%|!{;$!sm,Z!sI'2|!#7C1S2}!{8<!sZ,!{8%S2~!tE-q!sL4!zZ&30!zZ9!su-!zZ2!si-!zZ'31!t9-u!t95!z<%32!z<6!t6-!z<;!sI-!z<5!t4-!z<54!z</3!z<%33!sK5eO3Q!s>'!z<J6!z<35!z<H4!z</3!z<<34O2S35O2S36O2S37O2S38O2S39g02m_S3:!#Ja0!v+%!s:+!s7,!sB,!t_%1000!#Ma&2nPS3;Q1|Q20O2!#8z$Q1|O2S3<!s['!s?,21!sf1!t0'!sV$=g02o8S3>g02oTS3?!s|%!#ZD$0000i262Ha!v/$6Q3=Q3>!t0'!s}/!sC$!t`%DO2Q!tU,D!tU,E!tU2!ss%!t@&D!t@,!t:7E!t:3:!#FZ,@!vI,=!ve2!sB/A!tN3:!#FR&!sH'L!wE,!s<-N!v]31!s%+g022jS3@g023JS3AO1Q1nQ3AO1g02M4S3BQ11Q!s+$g0246S3C!yc$O2f2g02HmS3DQ11O1O4f1Q!sC%3O2S3EO4g024TS3F!sF$g0252S3Gg025VS3H!s;'6AS3Ig026`S3JQ3Jg027@S3Kg02S6S3LQ!sQ&Q3IQ!sG$Q3KQ!s=9g027`S3M!sB:8DS3N!sB;hS3O!uZ%:]S3!#@e$!{k$Qg02:6S3RQ!s<&!#NO%2S3S!uY$;@S3TO7S3UQ!t,9Q!t$'<GS3V!vm$S!ss'!#UW%2O3S3WQ3RQ!sG&Qg029SS3X!~m$S!sG%YO4Q3TO7O7Q!u[9!tO@!t%+Q!s|&UO2O3!tB$S!t#&!sfB!to0!sl'W!tj%Z!si&S3[!tolY!toY!vx%6O2S3\!vP+S3]O7Q1CQ3JO1!yV:!u'<UQ3[O7Q3]O7O8g02<j!sN,KO2S3^g02=Lf0!{z$>>Q1mg02>XS3_O!#Yu$mg02?8f0f2O2Q3_O3dg02?d!tx$^f1O3O4S3`i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#8H$;i2<4__x3!s4$<i2=4__x4!s4$=Q!~^-!#<q-f0f!#3~&Nf1f2O2S3aQ1Nf0!zA$S3b!#<},!s=%UO2!sZ'!sQ+WO2S3c!#9E$!sS0Y!sS/f!#9o%!tL,!t@&d!sW&2!#3N$e!t[$!y~%!sw0!y7%!#Lz&3ef4!#;H&!#6d':!s+$;!s+$<!s+$=f0!#6a'f;f<Q2Lf8O5i2>7__arith!vy$>i2?7__sat13!s7$?i2@!s7&4!s7$@i2A!s7&5!s7$Ai2B!s7&6!s7$Bi2C!s7&7!s7$Ci2D!s7&8!s7$Di2E!s7&9!s7$EO3i2F1H!wm$Ff0O1!#BR22]!#Fs-!#R;1!#Hv$2[Q!#Dp-!sh6!#@G,!sh23!t?'34!sf/!sc,L!#p+$!wG$5f4O2S3f!#Dr3!sI&3f!#U74!#Do8!sW,!#M%1!#Dl+!sz-r!te4!#Di'!so-!#Di1!sf-!#Di'g!t6-u!t65v!tY1!#Df'!t3-!#Df:!sI-!#Df4!t1-!#Df45!#Df-4!#Df%h!sK5eO3Q!s>'!#DfI7!#Df26!#DfG5!#Df-4!#Df<i!s5/f0Q2[g02]6S3j!un%!#pv%gO1O1S3kO2S3l!uL$!#?H$k!#pt0Q!#po-d!#r<%g!#R;%3m!va%1NQ3mQ!sr%!#P/+!wt0Q!sR'3!#Ps&O!{;66!sv'f6f5O2S3o!{;4!sI&3o!{;K!sW,!{;<!sz-!{;>!so-!{;2!sf-!{;+p!{;6!sN-!{;;!t3-!{;;!sI-!{;5!t1-!{;56!{;/5!{;&q!sK5!{;$!s>&!{;J8!{;37!{;H6!{;/5!{;=r!s5/Q!zo/!{4%h!{4%s!z{>e!z{&h!z{'tO!z{+tQ3sO2S3u!z{;!sR&3u!z{/!|`%!#j>1!#eU24Q!#gF-O1S3vO2S3wQ2KO2Q2LO2S3x!sn$LQ3wO2S3y!{|38!tw'f8f7O2S3z!{|4!sI&3z!#V,23{!|#<!sZ,!#V,%3|!|&6!t$-!|&>!sr-!|&2!sf-!|&+}!|&6!sN-!|&;!t3-!|&;!sI-!|&5!t1-!|&58!|&/7!|&&~!sK5!|&$!s>&!|&J:!|&39!|&H8!|&/7!|&<40!s/'1O2S4!s0$3O2Q3xQ3yg02]SS44!|;0k!zF$45!#q4$46!|>9h!|>&k!|>&47O!|>'47Q45O2S48!|>:!sR'48!|>+S49!{>3:!sw'f:f9O2S4:!{>4!sI&4:!#8<J!sW,!#8<;!sz-!{8>!so-!{82!sf-!{8'4;!{86!sN-!{8;!t3-!{8;!sI-!{85!t1-!{85:!{8/9!{8%4<!sK5eO3Q!s>'!{8J<!{83;!{8H:!{8/9!{8==!s51>Q46g02IKS4?!yZ3;O!yZ';f:O2S4@!yZ4!sI&4@!yZK!sW,!yZ<!sz-!yZ>!so-!yZ2!sf-!yZ+A!yZ6!sN-!yZ;!t3-!yZ;!sI-!yZ5!t1-!yZ5;!yZ/:!yZ&B!sK5!yZ$!s>&!yZJ=!yZ3<!yZH;!yZ/:!yZ=C!s51Df5O2i2G2H!#T'$GQ49Q44!vH2Q1Nfi!#5N%l!#5N&E!v?%1NQ4E!#6@%!sB$S4FO2S4G!vs&S4H!wa2Q!sa'4G!wb&S4IQ4DQ4H!#>z%!tF/j!tF&m!tF'JO2S4K!tI'J!tI&!sE$S4LO2S4M!tI$S4N!{|3<!u%'f<f;O2S4O!{|4!sI&4O!{|K!sW,!{|<!sz-!{|>!so-!{|2!sf-!#}Q,!{y2!sK-!{y;!t0-!{y;!sI-!{y5!t1-!{y5<!{y/;!{y&P!sK5!{y$!s>&!{yJ>!{y3=!{yH<!{y/;!{y=Q!s51RQ!yt+1Nfk!z=&n!z='S!z/&!s7$S4TO2S4U!z/&VQ!#704>O!z2'>f=O2S4W!z24!sI&4W!z2K!sW,!z2<!sz-!z2>!so-!z22!sf-!z2=!sK-!z2;!t0-!z2;!sI-!z25!t1-!z25>!z2/=!z2&X!sK5!z2$!s>&!z2J@!z23?!z2H>!z2/=!$'aDO2S4Yf8O2S4Zi2H2H5!sz$!#_I$Gf0O5i2I2H!#dr$IQ4I!#5x&!#6J'JO2S4[!vB$M!w&$S4\Q4RQ!s:&U!s:&]Q4Z!t%3!s{%f0O6!s:&2O6i2J2H!#em$Ji2K2H!u[%Kf:!sV'i2L2H!#sJ$LfU!s<&!#aD'!y8&]!#\5-!#`T2g!s2&!#Z2+!s`0!#TZ,!s`3p!s`'r!s^-!|{-!#HZ'f7f6O2S4^!|{4!#HQ&^!|{K!sW,!|{<!sz-!|{>!so-!|{2!sf-!#A,'_Q!|~5!sN-!|~;!t3-!|~;!sI-!|~5!t1-!|~57!|~/6!|~&`!sK5!|~$!s>&!|~J9!|~38!|~H7!|~/6!#82<a!s5/f0!vw']!uf/!z'$g01iBS4bQ3{Q43Q4bQ2[Q42Q2{Q3|Q41!u:'1Q3@Q!#z--!#y{$!#yY%!tB$cf1Q3EO4Q!#yY%Q3G!#r5O!#t:N\!#v'g^O2O3!#wl+!#t='!#s~<!t2T1yO2O3S4d!t5+O8Q3^Q3`!#s\$!#sP$!#sG$!x]$:!s+$;!s+$<!wD,!zo&Nf0!us$!#rD3^!xY%Q1\Q!#qi$!#q`&1!#n;%!#q>:f0f8f9!~],1O!#p`$>O3O3O3!#5D0!#37$!}b%2[Q!y}'!sA,3!$3]&!#W5$Q!#4^19O!#4^&9!#8S$e!#4^3!sI&4e!#4^J!sW,!#4^;!sz-!#4^=!so-!#4^1!sf-!#4^'fQ!#4^4!sN-!#4^:!t3-!#4^:!sI-!#4^4!t1-!#4^49!#4^-8!#4^%g!sK5eO3Q!s>'!#4^I;!#4^2:!#4^G9!#4^-8!#4^<hO!#4^02[!#>7&^!#\R%iQ1`Q46Q49O2Q4>Q!s7%!t#$Q4F!#fo'4HQ4I!v7$3j!#^:$Q4R!s/'!#^>0o!#FP$j!#^>%k!wQ5Q1Nfl!#G7%o!#G7&l!wH%1NQ4lQ4jO2S4m!#^>:!sR&4m!#^>,nQ4YQ4k!#Ga5?!t$'f?f>O2S4!#o]4!sI&4!#o]K!sW,!|+<!sz-!|+>!so-!|+2!sf-!#Ga<!sK-!|%;!t0-!|%;!sI-!|%5!t1-!|%5?!|%/>!|%&p!sK5!|%$!$If&!|%IA!|%3@!|%H?!|%/>!#GaHqf5!sq&GQ4n!#W_8m!zo&p!zo'rO!zo+r!{a&!sB$S4sO2S4t!#W_'u!wX2Q!sa'4t!#W_'vQ4qQ4u!#W_5n!tF&q!tF'wO2S4x!tI'w!tI&!sE+y!tF$!{j3!$;e&Nf@f?O2S4!#oK4!sI&4z!{jK!sW,!{j<!sz-!{j>!so-!{j$S4{!so'`!si/!{m$S4|O!{p7!sN-!{p;!t6-!{p;!sI-!{p5!t1-!{p5@!{p/?!{p&}!sK5!{p$!s>&!{pJB!{p3A!{pH@!{p/?!{pI~Q!yq+1Nfo!z:&r!ys%!z%&!s4&S50!z%%!#6p4BO!z+'BfAO2S51!z+4!sI&51!z+K!sW,!z+<!sz-!z+>!so-jO2S5!te-`!si/bO2S53!t92u!t95!z+;!t6-!~C%54!z/6!sL-!z/5!t4-!z/5B!z//A!z/%55!sK5eO3Q!s>'!z/JD!z/3C!z/HB!z//A!z/9S56O!z2157f8O2S58!sw$!#VV3Q4v!#WS3wO2S59Q1]Q4y!v|$Q4~Q!s7%50!s7%!su;!#WM0!s0$J!s+$Kf>!sJ'!s+$LfY!#W;2!#Es$2[Q!#B6$!s9$;!s9'=O2Q4Df0Q4A!#BB,LO2S5:!wY$BQ11Q4L!$%z-4KQ4N!v`%4[Q4\!v0%Q4RQ!sZ0T!$&V:4SO2Q4VO!#AX4!s?$]!sv&!#C9+Y!#C9+4{Q4|Q4~Q4{!t~'!|0'!}i$;!s9$NfAf@O2S5<!|<&=Q!~J2A!zb&<!~A4!s@-!~AI!sW,!~A<!sz-!~A25;Q5=!tM,`!u<%>!sT'!~+$?O!~+9!s|-!~+;!tj-!#92:!sI-!~%5!t1-!~%5A!~%/@!~%&@!sK5!~%$!s>&!~%JC!~%3B!~%HA!~%/@!#92G5A!wJ$2!#J-2tO1O1S5B!#J-$5C!{-61Nfq!#9a%t!#9S&D!vO%1NQ5DQ5BO2S5E!#B1&5F!we2Q!sU'5E!#6l'GO2S5H!zm3C!s}'fCf!s{$I!zv4!sI&5I!zvK!sW,!zv<!sz-!#:9=!so-!#J'1!sf-!#J'<!sK-!{,;CO2S5J!t3'gO2S5KO!{37!tY-!{35!t7-!{35C!{3/B!{3&L!sK5!{3$!s>&!{3JE!{33D!{3HC!{3/B!{3IMQ5CQ4b!yR0!zQ+fD!vg%N!yR4!zE'N!$8825O!yU<!sZ,!$88%5P!yX6!t$-!yX$S5Q!y[9DO2S5R!sx'jO2S5SO2S5T!yd,!sI$U!su'bO2S5VO2S5WO2S5X!yp6!tK-!yp;!u<-!ym$Y!ym8!sL-!~%&Z!yp0!t7-!yp5D!yp/C!yp&[!sK5!yp$[!ypPF!yp3E!ypHD!yp/C!yp7S5!#=l%S5]O2S5^O2S5_O2S5`O2S5a!#gA%5`Q4bQ5PQ5_!s/$QQ5^Q2{Q5XQ5]!s/$TQ5Wg02@CS5bQ5RQ5Sf2f1O4!#b-$!#b4,GQ5H!#Qy8r!#6b%u!#6b&cO2S5!$VH%Q5c!#7W%!sE+!#^h$S5fO2S5g!x_2Q!sd%h!wu$!#_]$S5iO2S5jQ1`Q5OQ5aO2S5kQ5g!#R55s!tZ&v!t;'lO2S5!$yD%Q5l!tZ&!sE$S5nO2S5!#WD$S5p!{^02Lf!$+q'fE!{A%q!}N4!sI&5q!#7zJ!sW,!#7z;!sz-!#7z=!so-!#7z1!sf-!#7z<!sK-!}0;!t0-!#@%:EO2S5r!sL'!vd$s!sO0^!t7/!}0$S5t!|f0E!}3/D!}3&uO2!sK3!}3$!s>&!}3JG!}33F!}3HE!}3/D!}35S5vO2!s$3S5wQ!y}+1Nft!zF&w!zF'x!z8&!s7+!#YG$S5z!#8]2GO!z5'GfFO2S5{!z54!sI&5{!#8]3|!z8<!sZ,!#8]&}!z;6!t$-!#8]%~!z>9GO2S60!sx'jO2S61O2S6!zG-!sI$3!su'bO2S64O2S65O2S66!zS6!tK-!w%$S67!zV6!u?-!#Bq$68!zY6!tK$9!sO'dO2S6:O2S6;!z\0!t@-;O2S6!$A_2G!z\$S6=!yX+!z_$6>!sN5eO3Q6>O2S6?!zbNI!zb3H!zbHG!zb/F!zb1S6@!x|&6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6!vA$H!#8x%6GQ4bQ5}Q6F!s/$~Q6EQ2{Q66Q6D!s/$2Q65Q5bQ60Q61f5f4!#8s0S6Ii2M2H!#R[$M!#9&$!#Sv,5j!#Sv25lO2S6!#Dd$!#gl$S6KQ5wQ!s:&!#T2$S6LQ6I!s{9!#S|,5!s0&!$f=+!sJ%GQ4|Q3jQ5>Q5?Q5A!s/$3Q44Q5CQ5HQ!#Bp'5OQ!#;}I4b!#;}$Q5bQ5UQ5V!#;xA5gQ5jQ!#:P'5mQ5pQ!#36$!~\%5|Q!wNJ4b!wN-3Q64!wN7M!wH@6JQ!w++6LQ!sT;!vyGf4!#X91@!#X91[!#X922[Q4C!#7k%[Q4!#EA02Lf=!#5R'=f<O2S6!#G14!sI&6N!#<aJ!sW,!#<a;!sz-!#<a=!so-!#<a1!sf-!#<a<!sK-!#<a:!t0-!#<a:!sI-!#MW4!t1-!#Fe4=!#<X-<!#4w%O!sK5eO3Q!s>'!#4tI?!#4t2>!#4tG=!#4t-<!#ye;6P!s5/!#ye2jO2S6!y_$4kQ4nO2S6RQ4YQ!s:%!t&$Q4!$aY+4uQ4!#9S%S!#]X,~!#yk8sO1O1S6!#^h$S6U!wW5Q1Nfp!#>'%s!#=r%6V!wN%1NQ6VQ6TO2S6!$>=+!xa0Q!sR'6!$?%&O2S6XQ57Q6UQ4?Q5M!#sK,6XQ44Q5FQ5GQ5MQ5FQ3jQ5dQ5fQ5k!s/$p!#jU5F!t\'fFfEO2S6Y!|c4!sI&6Y!#?726ZQ!|f;!sZ,!#?7%6!sL-!|i+!t$-!#?7$6\Q!|l8!su-!|l2!si-!$'V&6]Q!|o5!sN-!xP&^Q!|r5FO2S6_!t9'gO2S6`O2S6a!xJ5!tb/dO2S6bO!|~1!sr$c!tC';O2S6!%Hu2F!}+/E!}+&eO2S6f!sN3!}/$eO!}/OH!}/3G!}/HF!}//E!}/3S6!zG+hO2S6iO2S6!|u$kO2S6lO2S6mO2S6!|{$of8O2S6p!#8q,!#9k/G!zb$hQ5i!zb$hQ6KQ!sT;!#jd=B!#9Q1]!#9Q/6PQ3jQ6QQ!~Z+!~<;54Q56Q57Q54!tg$JQ5K!|Z$JQ5Y!~],5n!~Q&q!wl&5mQ5pO2S6rQ1\!#<3$O2S6sO2S6tQ5wQ6qQ4bQ6ZQ6n!#=a&m!s8$[Q6l!s/$\Q6k!s/$]Q6j!s/$^Q6iQ2{Q6aQ6hQ5bQ6_Q6`!#?54!#?7'6t!#T155xO2S6uQ5zO2S6v!{W2!sE&wQ6LO2S6xQ6oQ6v!#SA5u!#4t%x!#4t&yO2S6zQ!#4w%y!#5i%!sE+!#G}&|Q1`!#@Q$O2S6}Q!sY+1Nfv!sz&y!s['~!sl&!s7'7!#x;$S71Q!#Lu1I!#4d'IfHO2S72!#4d3!sI&72!#4d273!#4d;!sZ,!#4d%74!#4d5!t$-!#4d$75!#4d8!su-!#4d1!si-!#4d&7!#Lc6!sN-!#4d$7!#Lc6IO2S78!t9'gO2S79O2S7:!#4d5!tb-!#^K$7!#Lc0!sr$<!tC';O2S7=O2S7>!#4?/I!#Li$7?!#3q'1iO3S7@O2S7A!sQ3eO3Q!sA%B!#4mMK!#4m2J!#4m=S7C!tA0lO3S7D!tl,!#4s&S7EO2S7FO2S7GO2S7!yT$!uk$JO2S7KO2S7LO2S7MO2S7NO2S7OO2S7PO2S7Q!}s&7PQ4bQ74Q7O!s/$5Q7N!s/$6Q7M!s/$7Q7LQ2{Q7:Q7KQ5bQ78Q79!#H_4O3S7R!u;$!#Ha46x!#M'2!}+$7SQ1]Q6!#R@$S7TQ6}Q!s:%7!#y~$S7UQ!s{;!#M'G56!#Lq34Q5ZQ5\Q5kQ5ZQ3jQ5rQ5sQ5wQ5rQ6bQ!#KoF4b!#Ko,7Q6C!s/$8Q6BQ2{Q6;Q6AQ5bQ69Q6:!%\e$!vH1!#5?%!#9=5\!to$tQ5v!t`$tQ3jQ6cQ6dQ6o!s/$<!#3G2H!#3G'Hf!xv$V!#3G3!sI&7V!#3G3W!#3G;!sZ,!#3G&X!#3G5!t$-!#3G%Y!#3G8!su-!#3G1!si-!#3G'Z!#3G5!sN-!#3G%[!#3G5!t6-!#Y+$7\!#3A5!sL-!#3A%]!#3A/!|Y$^!t=';O2S7_O2S7`!~n0H!#A&-G!#3>%aO2!sK3eO3S7bQ!sA'!#3;IJ!#3;2I!#3;?c!tA0l!tf/!#A,+S7d!w%'eO2S7fO2S7!|v$hO2S7iO2S7jO2S7kO2S7lO2S7m!#3/&l!~l$XQ7k!s/$YQ7j!s/$ZQ7i!s/$[Q7h!s/$\Q7g!s/$]Q7fQ2{Q7`Q7eQ5bQ7^Q7_!{w9!{y0I!}y/vQ44Q6fQ6g!{j$f!{y$=Q6>Q6}Q6=Q7a!t;$3Q!#5'R4b!#5'%4bQ7;Q7J!s/$>Q7I!u'$AQ7H!u'$?Q7@!u';!~$<6g!u,$?Q6@!tv$?Q3jQ!xt$Q1`Q7WQ7mO2S7n!s:$@Q!~32J!~3+J!#:f$!$G[4!sI&7!$G[2S7p!~3<!sZ,!~3'q!~36!t$-!~3&r!~39!su-!~32!si-!~3+s!~36!sN-!~3&t!~36!t6-!~3&u!~36JO2S7v!sO'dO2S7wO2S7x!~90!t@-!~6$yO2S7z!}i0J!#>Q%{!}/+!~9%|O2S7}!sQ3!~<$~Q!sD$80!~?NL!~?3K!#LCGJ!~</I!#>N,8!xo$S8!s'$3O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<!|F&8;!{h$qQ8:!s/$rQ89!s/$sQ88!s/$tQ87!s/$uQ86!s/$xQ85!s/$zQ84!s/$}Q83Q2{Q80Q82!|O$~Q7|!|O=!~X<6@Q44Q7cQ7dQ7nQ7cQ!~Ft4b!~F&4bQ7BQ7G!~X$CQ7Ff0!tz9!t|&IQ7d!~0$DQ7E!~0$3Q7QO2S8=Q7DQ8!#I^3K!~0+K!zh$8>!~04!sI&8>!~038?!~0<!sZ,!~0&8@!~06!t$-!~0%8A!~09!su-!~02!si-!~0'8B!~06!sN-!~0%8C!~06!t6-!~0%8D!~06!sL-!#==$8E!~&0KO2S8F!t='!{1$GO2S8H!}Z0K!#==-J!~&%8IO2S8J!sN3eO3S8KQ!sD%L!~&NM!~&3L!#=C>8M!tD0lO3S8N!to,!~0,OO2S8PO2S8!yq$RO2S8SO2S8TO2S8UO2S8VO2S8WO2S8XO2S8YO2S8ZO2S8[!|3&8ZQ4bQ8@Q8Y!s/$AQ8X!s/$BQ8W!s/$CQ8V!s/$DQ8U!s/$EQ8T!s/$HQ8S!s/$JQ8R!s/$LQ8!}5$8MQ8PQ5bQ8NQ8O!~<?!#;i:!#I7,!s0'!s:91!s0&F!#n#&!#I6@4Q1\Q6zQ6|O2S8\Q1\Q7SQ7!vQ$]Q6}Q8\!#Um26~O2S8^Q71Q7nQ8^!sC$NQ1Nfw!#U0%z!$NB/!s4&S8_!zX$Q4bQ7pQ!#6F[2{!#6F%5bQ7vQ7wf4f3!vm5S8`!u~$!#Ly$!#LU+IQ8]!#Mv3!uH$aQ7U!uH$a!|3$_!||$Q!sm;f3!#M^/!#K^46rQ6!w0$6rQ3jQ6uQ5zQ6oQ6uQ6|Q44!#Co%7nQ7`Q3jQ7<Q7=Q8=!s/$y!yL$?Q!zWe2{!zW&5bQ8FQ8G!#E$?M!yp+!#9N&7e!tz$AQ7H!tk$A!tz${Q7|Q1`!x7%O2S8bQ7{Q8IQ!#7o1!%n|&NfL!#4/$c!#7o3!sI&8c!#7o3d!#7o;!sZ,!#7o&e!#7o5!t$-!#7o%f!#7o8!su-!#7o1!si-!#7o'!%\S6!sN-!#7o%h!#7o5!t6-!#7o%i!#7o5!sL-!#7o%j!#7o/!t:-!$/d$8k!#7A/L!#Bp$8l!#63'!#7l$mO2S8n!sQ3eO3Q!sA%o!#7iMN!#7i2M!#7i?p!tA0lO3S8q!tl,!#7i+rO2S8sO2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{O2S8|O2S8}O2S8~!|8'}!{c$eQ8|!s/$fQ8{!s/$gQ8z!s/$hQ8!|n%iQ8x!s/$jQ8w!s/$kQ8v!|A$nQ8u!|A$lQ8m!#L>A!#Za47HQ44!#CZ%8bQ80Q3jQ8KQ8IQ1`!~6%O2S90!s:$m!|C3M!|C+MfLO2S9!$]%4!sI&9!$]%K!sW,!|@&9!#{:6!s}-!|@%93!|@9!su-!|@2!si-!|@'94!|@6!sN-!|@%95!|@6!t6-!|@%9!%Pr5!sL/!|@%9!#d]-^!t:/!|@%98!{m0M!#A'-L!|=%99O2S9:!sN3eO3S9;Q!sD%<!|@NO!|@3N!#L/GM!#L/-L!|:-9=!u@%>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9G!#<m$2[Q9GQ4bQ92Q9F!s/$3Q9E!s/$4Q9D!s/$5Q9C!s/$6Q9B!s/$7Q9A!s/$8Q9@!s/$:Q9?Q2{Q9<Q9>Q5bQ!v9$!#L+C!#9\482!|?$MQ8PQ90Q8M!}D$dQ!~4n4b!~4&4bQ8oQ8t!~F$pQ8s!#L+C8P!}v$qQ8r!}v$dQ8~O2Q8qQ9=Q!}s2N!}s+NfMO2S9H!}s4!sI&9H!}sK!sW,!}s'I!}s6!s}-!}s&J!}s9!su-!}s2!si-!}s+K!}s6!sN-!}s&L!}s6!t6-!}s&M!}s6!sL-!}s&N!}s0!t:-!}s&O!}K0N!}s/M!}s&PO2S9Q!sN3eO3Q!sA%R!}pNP!}p3O!#;2>9S!tA0lO3S9T!tl,!}v,UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`!}y,`!}:$IQ9_!s/$JQ9^!s/$KQ9]!s/$LQ9\!s/$MQ9[!s/$NQ9Z!s/$OQ9Y!s/$QQ9X!s/$RQ9W!s/$SQ9V!~&$TQ9U!#KrE!#n'>!#Kr63O6S9!&6|$!#nB46sQ3jQ6wQ6LQ6oQ6wQ7TQ!sT;!#L['!#Le,!#Hf'!$9@4!#~m?n20110000102!s/$!s'$!sP&!sF$1!sFB0!sF~!tN;Q1F!&Uz%9be!%6i&!s+$!%F~$2fSg01hdQ1GQ1H!&m'+aO3O1S9cQ1Gg00GAf0f\O2i2N1i!s^$Ng0308Q9c!&Wk&g031Vfaf^f\fXO4fW!|@'!#453!&,G-0O2S9d!$;G'!#3K0!sO&9d!#3K%!&X_/!sz1!sd$!&R=$!sq8!sF-!$;M$2zf0Q2s!|8$}Q39!|A&38!s/$~Q37Q2{Q30Q36!#8L+!x{,Q2w!sa?4b!sa%!s/$1Q35!ss$2Q34!#9A0!yt00!x+6!w{:O8Q1Hf`O1fRO6g0334p,1v!wD+5!#4_,MQ1Ef]Q2TQ1Vf0O5i2O2p!yM%OO2!sO3^!sO,!sI%S9e!sJ&9e!%Cl$!sQ'`!sQ,g02[DS9!sq1a!sq3f1g02@^S9gQ1Ef_fa!si+1f\fYQ2TQ2jQ1VO1S9hQ!&KN0Q2T!yL'Q2TQ9hO2S9i!#<#%S9j!sO'Z!sO+9i!#<'/S9kO!#<-;!s[/!$C5:!t#0!$C6<!sq0!#<'0!sh0!$C8;!sL0!$C99!t30!$C:9!sJ0!$C;3!t40!$C<3!wQ$!#;z'Q9h!#;{%l!sM6eO3Q!s?'!#;vH!s]$!#;w/Q9hQ2kO3S9mO!#Fm@!sb$l!th0!#;w+n!sc%!s$5Q2{Q9jQ9kQ!%K&6CQ11!#5x$o!%Ju+!%J^VQQ3RQ!&BQ'!%K3GY!%I9&iO2S9pO3S9q!sl$Z!&C?,!%I@>!w'&1]f0Q3!&yD+3b!sy$Q!&<C$!%H`$f0Q2LO1!%HH$Q9je!#42%-!&IT%g02IjQ3Ag02JJg02K6S9r!s>%K_S9s!sL$TO2Q!s<$Q!s7&!&ue$O2!s6'SO2O3O3g02LHO2!w4'O3S9t!%O=2!s+$4cf2Q!&J//!s2'S9u!%OMug02N6S9v!u9$!s+$3\!wK&3vO2S9wO3S9x!%N}&K!%Ok'Q!wX&g02MR!t-7f4O6S9y!%OK-G!%Q<[!s+%!tR%;O2Q9wO3!yB'P!tb+!&F'&!t@,!t%@!se%^O2S9z!zj0O8!%P@Hi2P4__p!#9|$P!yP+!#4q&IQ2If!vf'{!v[$f0!&BO+!&w<$2;!sG$!u=$!s@+^Q1Nf2!&Db$9|O!&Q2/!%P^3Pf0Q3y!#8,'Q2Lf7fDO!&B3$>!td,!z0-!ya\9y!~SG9x!%U85!xkW\Q3Rg02AjS9}!wy-|O2S9~Q13Q2CO1!%VN'!xeI!#3X$!sv%9~Q1;O3S:0!xhR!x`5f2!#3|$9{!#95$]f2Q2!%to+9|!#40$!&zA$2^O2S:1!xGGx!xG2;!xG'!#:M%:1O2ef0O<O4i2Q3C!#@[%Q!#?K&f0O2!#B+'0012112!&Zr$R1e!sp$RfPfOfNfMfLfKg034H!#At11\!#Aw4!&s6-2aO2S:2!#B0'S2m!#KG$SO!'/|&\Q2]Q1V!#>}'O!#:d%!#BN3!sm+!sg'S:3!#C<+!sj2Q:3f0!sj3`!sj5!sI3a!sI3!#C&+!t03!s`2b!t'5!x'%!#D9-c!sK,!s8&d!t#5!#DM1e!t#3f2Q!#DH$cfefd!sD&2f`f]Q:2Q9hQ!#Y>0Q:!#3\+!sF$O2S:4!#YA2!sL+:4!#YBI!sX/!#YC%:5!#D=5!t#/!#D==!st/!#D=1!sh/!#D=<!sL/!#D=:!t3/!#D=:!sJ/!#D=4!t4/!#D=4:2!#D=$!#D/3:2!#D/W:2!#D/+!#CyD:2!#Cy$!#Cf8S:6O2S:7!#XD':7Q2{Q:5Q:6Q!#Cu5!#Ckh!%fc1aO2O3S:8!#D%M:8Q9pO3S:9Q3RQ!%f:,!#CvL!%el$aO2S:!&:>'Q::!#6v%Nf0Q1yO2S:!x?$!#D2'!{O'!#D8':5!#D8%O3!vOC!#:qU9zg02;`S:<!#Ay+!#:VIzQ3RQ!vs+!#:FB!wO$hQ!#?4'!#7M&=O!%hf/!ux-fQO2!#9Q&!unt4dQ:<!#<d,3Q1~!#=QS!y3%!#=C,!y3FsQ:;Q2!#Y['Q:=!y#%!#<l/!v#2M!v#,!~b$!#<R$1!#<R$T2_!#_?$Ti2U2Cm!s2$U!#7[%!#<]01!#<]+!sF$F!#<}6!s/%!t>$2OHi2V3Fa!~U%Vi2W3Fa!#E5$W!sbBFi2X4Csp!&5{$Xi2Y4Csp!#X{$Y!sb?0!sb$Z4Csp!tE%Z!sTE[4Cs!#Fu%[!sT'!#_U%!tf6\3CZ!tW%\i2]3CZ!t6%]!t6E^3CZ!t5%^!uuE_4Cin!$c[$_i2`4Cs1!t7%`i2a3Cn!%O\$ai2b4Hrng!s4$bi2c3Ci!'/=$ci2d3Cnx!s3$di2e4Eput!s4$ei2f3Ews!s3$fi2g4Hstk!s4$gi2h2D!#db$hi2i4Hinv!s4$ii2j2HG!s2$ji2k2HA!s2$ki2l2H!#g,$li2m1C!s1$mi2n1!#]n$ni2o2M'!s2$oi2p1!sS%pi2q3I0!s>%qi2r2I!vI%ri2s2i!s>%si2t2w!s2%ti2u1b!s1$uo").
Qed.

  (** the form with in()'s state unchanged: the change also misses the ctx's in_n / served cells *)
  Lemma ibmem_gen : forall (b : ibst) (w' : iw) (I0 I0' : Z) (M M' : word -> option byte) (F : franges),
    ibctx v -> IBMEM v b I0 M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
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
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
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
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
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

  (** r5: a store of left into its frame slot FA + 392 keeps IBMEM *)
  Lemma ib_rd_f400 : ibctx v -> forall a n, ib_rd a n -> disj_franges [(FA + 392, 8)] a n.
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
    ibctx v -> IBMEM v b I0 M -> IBMEM v b I0 (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 x)).
  Proof.
    intros b I0 M x C HM.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (bx_am v C) as (Am_C & Am_F & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2. unfold IB_SAVE in *.
    assert (HA : agree_out [(FA + 392, 8)] M (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 x))).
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
    - pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
      pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
      destruct (bm_put _ _ _ _ HM) as (p0 & Cp0). exists p0.
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cp0].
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
      zlib 1.4 (unit-d           ): the slot is FA + 296; the lemma keeps its 1.3.1 name so its callers need not change *)
  Lemma ib_rd_sw_f288 : ibctx v -> forall a n, ib_rd_sw a n -> disj_franges [(FA + 296, 8)] a n.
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
    IBMEM v (bput b p) I0 (wbytes M (zw (FA + 296)) (Z_to_le_bytes 8 (W + p))).
  Proof.
    intros b I0 M p C HM Hp.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_am v C) as (Am_C & Am_F & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (HA : agree_out [(FA + 296, 8)] M (wbytes M (zw (FA + 296)) (Z_to_le_bytes 8 (W + p)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
    assert (DjF : forall a n, (forall x, a <= x < a + n -> ~ (FA <= x < bc_sp v)) -> disj_franges [(FA + 296, 8)] a n).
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
    - exists (W + p). apply cell_write_same; lia.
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
