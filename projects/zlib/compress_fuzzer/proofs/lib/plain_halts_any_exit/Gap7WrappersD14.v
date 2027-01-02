(* the zlib 1.4 twin of Gap7WrappersD, RT's inflate at 1.4. Cut: untainted top-level declarations (imported from Gap7WrappersD), 1.3.1-only declarations no 1.4 consumer needs. *)
(** * Gap7Wrappers — GAP7 FINALE: the three pump-face config wrappers,
    CLOSED.

    OWNER: q7-decode worker fork (zlib z-repro campaign, 2026-08-21;
    finale 2026-08-22).

    The three targets ZRepro_Pump_{default_zlib,l1_raw,l9_gzip} are
    proven OUTRIGHT.  The last supply — an earlier development run's selection heads —
    LANDED with the g1-gap7 train (closed, 48 pure
    ADDs): the frozen head Props live in-tree as
    GtBodySelect.{ZrBodySelect, ZrBodySelectHead0} (the STRICT round-3
    texts, lineage GtBodySelect.v md5
    , — the
    ONE-premise swap vs the re-freeze: the declarative decode
    premise is the STRICT decoder Gap7Strict.dec_stream_from_strict
    (landed ); h_check/h_total conjuncts as adopted at ;
    Head0 deliberately conjunct-free, raw wrap-0 has no trailer gates),
    and the head PROOFS in
    BsAsm.{zr_body_select_holds, zr_body_select_head0_holds} (+ the
    fueled zr_body_select_fuel_holds ladder), each posed at its
    wrapper's use site.  The former Section-Variable rows
    (Hsel/Hsel0/HselC, the Hroot pattern) and their local Prop copies
    are RETIRED — the landed texts were verified TOKEN-IDENTICAL to the
    local copies at this edit (verbcheck_final.py, PASS both pairs).
    The ONE shared MODULO residue row [Henough] (EnoughFits_STMT) was
    already RETIRED — DISCHARGED by g6's landed
    EnoughFitsB14.enough_fits_capped_final (window g6-enoughfits, gate
    , FULLLOAD 1239).

    FINAL CENSUS — SUPPLY AND HEADS COMPLETE: ZERO hypotheses, ZERO
    axioms (all proofs Qed; Print Assumptions closed):
      ZRepro_Pump_l1_raw_holds       : ZRepro_Pump_l1_raw
      ZRepro_Pump_default_zlib_holds : ZRepro_Pump_default_zlib
      ZRepro_Pump_l9_gzip_holds      : ZRepro_Pump_l9_gzip
    (naming per the campaign's zero-premise _holds convention, matching
    ZReproL0E.ZRepro_Pump_l0_zlib_holds).  Each completes its config
    end-to-end with the landed rt legs (RtL1Model / RtN1Model /
    RtL9Gz{Model,Stream,Final} consume exactly these Props).
    Retired rows: Hrawstrict/Hzlstrict/Hgzstrict — the three INTERIM
    strict-supply rows, RETIRED: q5 stage-2 LANDED
    (ZREmitDecode.{raw,zlib,gzip}_body_strict, , each of shape
    build_accepts_of_kraft_STMT -> EnoughFits_STMT -> <row>, the row
    texts VERBATIM the retired rows' — token-checked at this edit) and
    the bridge LANDED (Gap7Bridge.build_accepts_of_kraft_holds,
    , closes the first premise); each row is DERIVED IN-PROOF
    at its use site from landed names alone;
    Henough — the LAST residue row, RETIRED: g6's commission LANDED as
    EnoughFitsB14.enough_fits_capped_final (window g6-enoughfits, gate
    , 18 pure ADDs, B14 pin ; the
    r4 addendum is the commission record), consumed BY TREE NAME at the
    three derivation sites;
    Hdecapp — supplied by
    DecappStrict.dec_stream_from_strict_app (LANDED strict twin; the
    mod-8 premise carries over unchanged);
    Hzltail/Hgztail — CONSUMED from the LANDED
    Q6TailPos.{zr_zl_tail_pos,zr_gz_tail_pos} (q6 F5, ): the
    ratified spellings PLUS one nil-fixed-point premise each (q6's
    o_put = 0 corner), discharged in-proof at the entry-pinned h_check
    via Q6TailPos.{adler32_z_nil_fix,crc32_z_nil_fix};
    Hzlpad/Hgzpad — folded into the interim strict rows (the strict
    body_valid mirrors subsume decode success AND pad exactly as the
    lax ZREmitDecode.{zlib,gzip}_body_valid did at F4).
    Hzlfdict: DISCHARGED, F2 landed DeclIface 4th clause.
    Hrawlen: DISCHARGED, g6's ZReproG6RawLen landed in window
    q7-amend11 at the pin (theorem [hrawlen], statement
    verbatim); consumed in-proof at the use site.
    The PRE-re-freeze M_TYPE head (ZrBodySelect) kept below for
    provenance only; NO wrapper consumes it (the check/total gap).
    The positive zlib header step (was a residue) is DISCHARGED in this
    file: zr_zl_entry_pos.

    Composition per config (EVERY name LANDED in-tree):
      supply   : ZRRawShell.zr_emitter_l1_raw_frame /
                 ZREmitClose.ZRepro_Emitter_{default_zlib,l9_gzip}_holds
                 + the LANDED strict rows
                 ZREmitDecode.{raw,zlib,gzip}_body_strict (),
                 each derived in-proof from
                 Gap7Bridge.build_accepts_of_kraft_holds ()
                 + the landed EnoughFitsB14.enough_fits_capped_final
      pad      : folded into the landed strict rows (strict
                 body_valid shape — decode success + sub-byte leftover)
      init     : ZrRawAsm.zr_init_m15 / L0C.zr_init_15 / (gzip: local vm)
      entry    : (raw: none — Head0) / Q6ZlibEntry / Q6GzipEntry
      body     : GtBodySelect.{ZrBodySelect, ZrBodySelectHead0} via
                 BsAsm.{zr_body_select_holds, zr_body_select_head0_holds}
      tail     : Q6RawTail.zr_raw_tail / Q6TailPos.zr_zl_tail_pos /
                 Q6TailPos.zr_gz_tail_pos (zlib+gzip tails LANDED, q6 F5)
      fuel gap : GtInfTotal.inflate_model_total_reach (DynTblOk_holds)
                 + Q6AsmSupport.zr_loop_uniq — the driver runs inf_loop
                 at its OWN fuel while the heads' k is unbounded; the
                 landed totality theorem + loop uniqueness close the gap
                 with NO head re-freeze.
      leave    : Q6AsmSupport.zr_leave_done_fin
      flush    : ZReproL0E.zr_inflate_transfer (Z_NO_FLUSH leg)

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Gap7WrappersD14 () := KReplay.lz_vm "#$p1I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate4Strm00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list00C!tjq4Base4zarr!tG25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!uD?1!s`>t!s`@2!sD=8positive!sKI3C9!vPb9DeclIfaceASymbolId!s8+<ZlibHeaderOk!va82eq!v`>4land!xBw2u8!v<G!wh=6shiftr!sF=modulo!sF<3add!sC=mul!vL:x00!}6z7InfStep!|St9!t/&14:inf_step14C8!z5cZReproL0C5zr_ic!swn3zrq!sud;Q6ZlibEntry6zr_zi0C!#4k:3appK!#50@2!sFB1K!y+~tep01!v0p9!v0$st_t!u-z4Mode0<C!|T76eq_in!}5=9mod_smallC4!sI&9micromega9SatDivModCZ_mod_nonneg!s,&!sz<7div_mod!t_83not!~k=div!sC<=mod_pos_bou!uH>!sM$neg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL'I!v@5:ZM!s1';!tV%!xE$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#?M<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option!tZK3!vCF5!wn<8B!sJ&C!z?@CZ!sT$Checker_soundK!#?n:1!xe=bool00K!sFA1!tZA=!tZ0C!{U<4f!#4K54Znat5Nat2Z9is!#3t&!wQ<length!#@+<of_nat!#>#q5Chunk4zlen!#5=78!#6v$_!ur7;ZifyClasses;rew_iff_rev!w9<3na!#;\>!sE$1!t7B5mkrel!tz9!tN%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!uj@0!~AE3!}WI1!#B1m8zlen_appI!#>,~!#F8r!t+'6q_mode!#@9~01!#HD~f_HEAD14!v>z9inf_FLAGS!t/z8inf_TIME!xO{inf_OS!v=~_EXLEN!t/~_EXTRA!wF~_NA!wF|;inf_COMMENT!u9~_HCRC!t-z!|t$DICTID!u8~!t0$!|s~_TYPE!v@~!t-$DO!t0~_STORED!|x~_COPY_!wK~!t/$!#8]{!|z$TABLE!#8^s!t3,=inf_LENLENS!t5~>!vL%DE!t6~!#<1'LEN_!t2~9!t2&!#=<{!u;'EX!#3H~_DIST!#8u~DIST!u9}!wL$MATCH!t/z7!wL$I!u6~f_CHECK!y\~_LENGTH!y\~_DONE!wH~_BAD!t,~_MEM!v<~_SYN!#@Vz6h_wrap!t+z5s_hdr!t'z4q_s!#dv=eqb!uL{q!#P,~Mode0=!#S?y2NB!#S=|inf_nb!x\}br!#^@;4andb!sD=neg!tftZBitsIn7br_hold!#3ezqset_br!t,~t_st!#:=zset_check!{6z6IStat!#[Q|7w_wbits!#5v|win!wC~!u4x8Checksum7crc32_z!wC{h!yR%!#kNA2!~8z;br_initbits!#8;~02!#~h<orb!$,jAl!utz:br_bits_of!#7x{ba!#65r;!t&&Fast@MSG_HEADER!#GIw4Base:Z_DEFLAT!#W&s!uA/BMSG_UNKNOWN_METHOD!#A/<ltb!{x~drop!#3Zu!ud/?MSG_WINDOW_SIZ!#g+{qcheck!#6|~flag!#92z8set_dmax!#8+z9adler32_z!#5T~0:!$49~tep02I!{ty2BR00K!t&}1!#4^v5zli!#ML>sub!wVz2NB!$AW=8eqb_spec!#{5;7reflec!$I+t!w:'5br_!#Bkt!#JE-ave!t,~n!$7+-!xG4pow!sC<?!$Et$_div_pow2!$6x?1!$;k;sym!#@;<ltb_ge!$;hBdiv!$;h0K!$02?!$9#/!$3OD5Psatz06!sOK2!tLN1!vS@!$4lF7!$'QD5!smF3!$J%75False00!$'kc=Gap7WrappersD>z!#R\$2_fdict!$6&9x!#4zs!#3[&:zset_adler!$,AzIHdr!#86t!#?j&!#Qv%!$H^z!u4%!t+}Win!#:Fzzero!u-|Cu!$@I/!$Y&53!tJ|Tab!wX|6TblRef!wZztnon!#c~{IBld!v6|5InfS!$RU|2OB!w9y4Z_OK!#7Z{cinfo!t+r=!t++shr4!#@}}bits!#?q79False!$Ta?4ones!sD<9land_!sI$!v:q?!v:+land15!#BoAl_mul_pow2!wj~r8!t'r@!u[0255!t-r<!t-+val!$EJm<!#n}$_pull!#DyK4!#C:=3Pol!$T;F4".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

(* ===== fast-shadow insert (fastshadow bed, Gap7WrappersD, batch JG6) =====
   Context-shed Zify pre-hook: revert every arithmetic hypothesis into the
   goal, then clear every remaining clearable hypothesis, so each [lia]/[nia]
   pays zify preprocessing only for the arithmetic facts instead of the full
   context.
   The hook is restored to the Zify default at the END of this file, so
   importers see no net redefinition. *)
Ltac gap7wrappersd_fs_shed :=
  repeat match goal with
  | H : (_ <= _)%Z |- _ => revert H
  | H : (_ < _)%Z |- _ => revert H
  | H : (_ >= _)%Z |- _ => revert H
  | H : (_ > _)%Z |- _ => revert H
  | H : @eq Z _ _ |- _ => revert H
  | H : not _ |- _ => revert H
  | H : @eq bool _ _ |- _ => revert H
  | H : @eq nat _ _ |- _ => revert H
  | H : (_ <= _)%nat |- _ => revert H
  | H : (_ < _)%nat |- _ => revert H
  | H : (_ >= _)%nat |- _ => revert H
  | H : (_ > _)%nat |- _ => revert H
  | H : @eq N _ _ |- _ => revert H
  | H : (_ <= _)%N |- _ => revert H
  | H : (_ < _)%N |- _ => revert H
  | H : _ /\ _ |- _ => revert H
  | H : _ \/ _ |- _ => revert H
  | H : _ <-> _ |- _ => revert H
  end;
  repeat match goal with H : _ |- _ => clear H end.
Ltac Zify.zify_pre_hook ::= gap7wrappersd_fs_shed.
(* ===== end fast-shadow insert ===== *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsIn Inflate DeflateSpec StepReach
  DynTblOkHolds.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  DeclIface ZRepro ZReproL0E ZReproL0C ZReproQ6A ZReproQ6I ZReproQ6W
  W2Stream Q6AsmSupport Q6RawTail Q6ZlibEntry Q6GzipEntry GtInfTotal
  GtAdlerChunk GtCrcChunk GtDecPump ZRRawShell ZrRawAsm ZREmitClose
  Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Decapp DecappStrict
  Q6TailPos ZREmitDecode ZReproG6RawLen GtBodySelect BsAsm.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7WrappersD.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Spec.PngModel.Inflate14.

Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  Supply arithmetic: the deflateBound ceiling fits the u32 budget at
       the 64 MiB input cap, at every config.
   ========================================================================== *)


(** The raw-pump length reduction at q5's OPEN face — kept for
    provenance only: the bound landed first by the g6 route
    (ZReproG6RawLen.hrawlen, consumed at the wrapper's use site),
    so no proof consumes this lemma. *)

(* ==========================================================================
   0b. The POSITIVE zlib header step (was the Hzlentry residue; DISCHARGED
       here).  FDICT-clear now rides ZlibHeaderOk clause 4 (F2 landed).
   ========================================================================== *)

(** Single-bit tests through division: both directions of
    [Z.land v (2^p) = 0  <->  (v / 2^p) mod 2 = 0] at [0 <= v]. *)


(** The 2-byte LE hold, normalised. *)




(** [hold >> 4] decomposed: quotient/remainder form for the CINFO and
    FDICT reads. *)



(** THE POSITIVE ENTRY. *)
Lemma zr_zl_entry_pos14 : forall z b0 b1 rest obuf put cap,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  ZlibHeaderOk b0 b1 ->
  Z.land (u8 b1) 32 = 0 ->
  exists z' dm,
    inf_step14 zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
    = InfCont (zrq (zr_zist_t M_TYPE dm) z' ([b0; b1] ++ rest) 2 obuf put cap).
Proof.
  ltac2:(KReplay.run1z (kr_t_Gap7WrappersD14 ()) [] "#+F@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g001NS11Q11g001lS12Q11O1g002LQ!s>'3eS13g004@S14g004\S15f5O2g005:S16f5g005VS17g0064S18Q!s%7g006YS19O1O1S1:O1S1;O1S1<O1S1=O1!s>%>O1S1?O2O2S1@Q1@g007>f7f6!t>$8hS1A!te%9BS1Bg009`S1Cf7O1Q17Q1=O1S1DO2Q15O3Q13Q!sU$Q1BQ1Cf9!sK$g00;7S1EQ!s%&!t_&FO1S1GO1S1HO2!sr$!tl$I!sm&3Q14Q15g00;\S1J!su,Q!uA%KO2S1LO2!sM$L!s>$!sx$MO2O2!tW+g00<<S1Ng00<\S1Og00=9S1P!su+?O2Q1Cf8O1!tS&EQ!tc%QO1S1R!uO+!uL-8O1Q!ui+O2!vF$=VS1SQ10!s%$S!x9%Q1Ag00>0S1Tg00?QS1Ug00A5S1Vg00BFS1Wg00CUS1Xf=g00DiS1Y!u&%EFS1ZQ11f<Q!s-%;g00EfS1[!yF$O3O3f:O3S1\Q15f9f8f7O7!tW$FFS1]Q!t$$GgS1^g00I>S1_f0O2S1`f1Q1\!u^$8!wO+a!sg+1O3i202dmpB0120O2i212z'!s4$1O2f1!u~0;O1Q!x&%!wz2Q!wu%<O1Q!wm%b!wm&bQ!we2Q1NQ1OQ!wV%<!wV-;!wV%!wF8;!wF3!tJ6=!tJ+c!tJ&c!tJ@=!tJ-<!tJ><!tJ1Q!xc7Q1TQ1UQ1VQ1WQ1XfAQ!xE$!x8&@!s-&?Q!x;/>O3S1dQ15f=f<f;O7O2Q!x6$Q!wz%dQ1a!sA+1O3!wg'!wa+0!ux3?!ux+e!ux&e!ux@@!ux-?!ux>?!ux3!ss7A!ss-@!ss>@!ss/!vkHE!vk0D!s-&C!vk0BO3S1fQ15fAf@f?!vk4fQ1a!sA+!vk:!uI4C!uI-B!uI>C!uI/g00J\S1g!ss%fE!sh$S1h!uR'1Q1Bf0!|T,i221z!tU$2f9fEg00K8S1i!s_$g00K[S1j!ta'h!t]&NfDQ!#7g&k!tc&!xv%k!s1,RO2S1l!s4'!uM+NfG!ta&m!st+F!s8&nO2S1o!sa$O2pB1000!s+%Q1j!u@&!sv%fE!t6,!s`$p!s4'm!s_5!t>'q!sb&GO2Q!sW,NfI!sF&r!sa1S1sg00LLS1tfH!sI$g00LmS1u!vf'?!w7$S1vO1S1w!s<%fI!u_'?g00MFS1x!t/&O2Q1rO2O3!t,%g00McS1y!sD&Q16!uD,z!|h-NfJ!s<&{O2S1|!sO${!sx&!sq+NJS1}!sP&!sH$!tj$2S1~!sq$!s7%NfK!sq%20!v]%20!sL$!sn-O1S21!sM&Q1v!u`'xfL!s9&5!u6-OWS22!s@+!sS+NfM!t5&3fM!sU'Q1x!s=+4!sM&N!s6&5!s6$t!s6&Q!vi+O!vi+Q1xfO!sT&6!yJ%!s5'7!vq,Q1y!s=&Q!va2P!sS&8!v<%28!v^0Q1}!sH&Q!vN2Q!s^&9!vN&9!vN0Q21!sH&!vI0R!vI3Q22!s;+!vD-S!t'&:fS!vD/!s=';!sM&T!s6&<!vD%!v2%f7!s<$f!x7$RO2S2=Q!zW,R!zW%2>O1S2?!s<'!s^$!up%f1O2S2@!v~'RQ1xQ2@!}/&Q1N!s3,!th'S2AQ1y!s>'S2B!zo'!s4$C!w4/!t8&9!t8%2O2S2D!sN&E!wF&E!~B0S2FQ1}Q!sL+G!t&$!u;$2S2H!wX'R!t&,:!t&%3O2S2I!s\&J!wj&J!wj0S2KQ21Q!sL+LQ2>!wq+!st&;!st%4O2S2M!#6b+!sg'NQ22Q!s?&S2O!sg-!t]'<!sg%!t}$P!sg%2P!sg,Q!v}$!s?%S2R!sa0=!sa%6!x6+!#9~$!vl&f\O2S2TQ16f\!xu&U!sC,^O2S2VQ16f^!sC&WO2fVQ!s:%_!s:&X!sW,a!wE$fa!s@&Y!s@,bO2S2ZQ16fb!sC&[O2f[!sD&cO2S2\Q16fd!sD&]fNf5O1!#6F'f@!w7,^fNf2!sB/HO2S2_!sE'`!uW$[g00P=S2aO1Q12Q2aO1g00PiS2bQ11!z^%cg00QGS2d!#Kx&QeS2eg00RIS2f!s;'S4S2gg00SSS2hQ2hg00T3S2ig00TSS2jQ!sQ&Q2gQ!sG$Q!sB$U7S2k!#Fy$UbS2l!td$9O2S2mg00VES2ng00VlS2o!sA$!um$pO4g00WOS2qO7S2rg00WoS2sQ2hO1Q2e!t:7Q!tQ9Q!tL$Q!t+&!yQ$tg00XQS2uQ2mO4Q!t2%vQ!t,&g00Y8S2w!ss9vQ2rO7O8O8g00Y\!sK,iO2S2xg00Z>f0f2g00[0S2yg00[JS2zg00[jS2{O2Q1AQ!s6$\Jf0f2O2Q2{O3dg00]6!tr%f1O3O4S2|i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126S2}!su$6f0!vt$!y;&!x`$~!zP,2O2S30Q16f2!sM$!#=30pB1126S31f0fhf3f4O3i277__arith!tE$7i286__sat2!s6$8i29!s6%3!s6$9i2:3H17!td$:i2;3H16!s3$;f1f0O2n20010!s#$12!s/&i2<3H15!sM$<i2=3H14!s3$=!sZ?>2r1!tB$>i2?2q!s2%?i2@3H1!t[%@i2A3H1!tx%Ai2B3H1!sM%Bi2C3H10!s3$Ci2D2H9!s2$Di2E2r!s>%Ei2F2q!s2%Fi2G2H8!s2$Gi2H2H7!s2$Hi2I2H6!s2$Ii2J2H5!s2$Ji2K2H4!s2$Ki2L1r!s1$Li2M1q!s1$Mi2N2H!tw%Ni2O2H!tv%Oi2P2H!tu%Pi2Q2H!tP%Qi2R1H!s1$R!s+$!t[%9i2S!wG%!t;%SO3O6!#Ej+E!#O@-!#F=$n!#5b-Q1Jf0!#J~$32!yM%32!#J~%!#F>%6fFQ1ifFQ1?Q!#F4+n!y}&hO2S33!#8-%!sx$33O2Q!#Ez7!#Cw$S34!sb&m!#7F%!#E44F!{'/FO!#E1,34!sT5!s~%Q2_!sM$|!sE1t!#Ea&35!#A;+J!#A;/!#Ch$O2Q1{!#=2,36Q1y!#DV&37!#A4/20O2S38Q16Q20!|X0S39Q1}!#DB&3:!#A32!#C_$S3;!w3&;!#<G03<Q21!sK+=!#@i+24!#<,-3>Q22!#D%&3?!sM-5fN!sL,@Q1x!#D?&3!sF%7!xl$t!#CY'!v0'P!v00P!v0'28!#D80!#CX&!v&/9O!#?f$9!v#0Q1}!#CN'!uy1!#C<$S3B!uy&B!#D-3!#C^22;!#D#1S!sG3<fT!#Cu-!#Ce%3C!ud$NfU!s6&D!sS$=Q2AQ2BQ2FQ2GQ2KQ2LQ2NQ2OQ2QQ!#?1$!#>p1]!uY$f]!sm&E!s@,_O2S3FQ2XO2fWQ3FQ16f`!sM&GQ13Q2ZQ2[!s/$\Q16fc!sB&HO2f\!sj&dO2S3IQ16fe!sD&J!#>H%!#>5'2`Q2}Q31f0fi!#7@$!~L$7!~h/!#6r$!#6kB!#6d$!#6]B!sx$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#4X$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#56/!s+$!#5+%!#4c,F!#4c%K!y[&K!#Xc'!#5<$m!s+$!#E$0!#;a&!#3~&!yk&0122f3fGQ1ifG!#5<&o!#5%-1oO!#5%7r!sw%34O!#4w8qQ1sQ1j!#QD'!x\$IO2Q1pQ38!#4V2!#Pw&!}I'K!}I0!#3X$O2Q20!}I1!#Pf&!}I-!#3d$6Q3!#HS$!}I/!#Pg&!}I-23!tj%23!}?4M!|v23A!}?2N!}?37fO!sF,6!s9$8!#3y%P!uV2Q!uV0Q!uV+9!uV1Q!uV6B!uV&B!uV4R!uV6:!uV&:!uV4!#3N23C!uV2T!sG3DfU!#3o-!#3_$!#3l%V!s3+!#3iO2VQ2W!#3X+`O2S3LQ3GO2fXQ3LQ!#Jq$2\Q3HQ13Q3IQ2]O2f]!sV&eO2S3MQ16ff!tN$!#3A=j!#3A~!#3A~!#3Ad!~h1!#]T$Q1nO!#a5/!#3A<!#?&&N!#Us'!#3C-0!#3C-!~S&Q1OQ3N!~z$S3O!#AW/OO!#3T5!#>q'PQ1{O!#3V735Q36Q37Q39Q3:Q3<Q3=Q3>Q3?Q3@Q!#=w0!s{&!#Yb%3Q!u-,!#Wb1!#<|&Rf1O2S3S!}K'RQ1xQ3S!tV&Q1N!s3,!}T-!s;'Q!#WT7!#Yl%3T!#K?$U!#T<$3VO!}t%V!u[0Q1}Q!sI&Q!#WF7!#=k&Wf3O2S3X!st&Y!vw%3Y!~<3Q!sI&!#WC5!#>N&Zf!we$[!x@/!~Y&Q!s<'!#W@4!~F%S3\f5O2S3]!sN%3]!~w-Q!s<'!s^/W!s^&^!#W@'Q!#?K-WO2S3_Q16!sO+`!sC,XO2S3aQ16fX!sC&bO2fQ!sD&YO2S3cQ16fZ!sD&dQ13Q2TQ!#X%$!s/$!#Wm&2XfG!#3%%!~x+af6f7!~x0!~r%A!s+$B!~rBC!s+$D!~rB!~H~!~B7!#J4$!#hg$!xL'g00]US3eg00^:S3fQ11fGO2S3gO1!vi%g00^ZS3hQ3g!#m3$!#L`%!#=4%fIO2S3i!sx&!~,%i!~,8!#<W$fKO2S3j!zi&k!#>_2!}]$3PfJO2S3l!z-&!}V'3j!}B1!sl%O2Q3k!}:2j!}:>!#=Y$fLO2S3m!tV&nO2S3o!}:$n!}:5m!}:>!#>-$fMO2S3p!st&q!}7&q!}75p!}7;!#h7%3rfNO2S3s!}78s!}7;!#?0$fOO2S3t!tT&uQ3t!}70!s?'v!sa,3QfPO2S3w!sA&x!}60QO2Q16!#?V'!xK%hQ!y<%QO2O1O2fK!sS&S!sS%!#>^&!sj'!#51$!#>H'!sj1U!sj&PQ!~$%Y!sL&1Q1[Q!#`C-Q2cQ!#`/%!#^>;!#]Y'Q2vO8Q2xQ2|!{s$!}{%!#Ud$!#YJ$!#\X$!tn$0O2Q2~!zC+126f0!to,YO2O1fAO!#W0$!#Zc$H!s+$I!~`BJ!s+$K!~`B!~6Ni2T4cst!#Y,$T!}R+_:S3yfGO1O2S3zeQ3zg00`TS3{!#:p%3y!#yA%J!s-&I!#yI-S3|O1Q3yfH!sh%!#^s$AQ11f0!yr$aQ3yfIO1!|o%0122g00a2!#;x+3hg00a]S3~Q3~g00b<S40O1O1S4!s'$2!vl,HO2S43O1S44O2S45!t/&!s4%6!#ye'46Q46O3g00b[!t3$!t`&O1!te$i2U1x!tY$U!s>-!#e:$c@!u3&1f0O3O1i2V1y!sR$V!sX&45Q46g00c^!t%'!s%/O!t0$!t''!s19O!sS&2y!tB%dD!tM+dgQ1O!xa%O4O2i2W1!$,H$Wi2X1n!s1$XQ42Q1ag00eKg00f0S47!tP,3hQ3h!tH:47!tB%Q3hf0O1O2!s>'1Q1a!sA&1aO2O<Q44Q44!s9&44O2OB!vt%!s9'6!sL$3eQ43!#86&!sN$Q1jQ!#6u&!}b&l!#7s$3o!#7O2!#6c'!#7E'm!#7E0m!#7E'n!#7E1m!#7E4!#63$6Q3q!#6~4p!#6~7!#5d%S48!t{%48!#6m4!#6/23v!#6Q2t!sH3xQ3w!#65/!#5r$!v{$!#62$RfQO2S49!tM&:!sA$!#5F&!sQ$6!#N4'!#E-'a!{m,R!#5L$S4;Q4;O3fL!sa&T!sa%!#Bi%4<Q13Q3_Q3`!sm9V!sm'=Q4=O3fQQ3cQ3d!sP$!#6<=!#m==g00fOS4>Q!#mH+aO2S4?Q2mO3S4@g00g2S4AQ4@!#mP%!#6eE!u2,f0O2S4BQ4B!w#$!#6j1Z!uF$1!#6h~!#6hH!#6`$O4!#5:-!tr%Q3|O2O!|a%Q46O3e!yL'}!#6'+!#6H$4CO3eQ3y!$1L%3|fHO3O1S4Dg00gY!s7%2!#C''4DQ4CO3Q2yg00hmS4Eg00jKS4F!$2=%L!$2=/K!#7z+!$2=,IO3Q15fHfGfFO7O1S4G!zB%!st$kiS4HQ4G!#O>$4EQ4HQ4E!$3b;4EQ1Tf2g00mGS4I!$3o+P!tX0O!s-&N!tX0MO3S4JQ15fLfKfJO7S4KO2g00nkQ4KO1g010L!s0'1l!s0'3J!s0'4!sN+6!sN+7!sN+9O!s0':oQ1VQ!t'%1<Q!s3->1!s3-?QS4L!s6-A3!s3-BU!st'D6!s0'EV!sG-G;!s3-Hb!s3-J!u#+Kn!s0'MQ!s0'O3!s0'PS!s0'R!t1+SW!s0'U!s:+V!s:+X9!s0'YY!s0'[8!s0'\!sN%n0112U000P0!s#b!$8U-4JQ1a!x#'O1S4MO!$8X3!#:t$!#;J&1^7S4Ng01_US4Og01a2S4P!yF&M!yF0L!{$,!yF-J!zx%IfHfGO7S4Q!$HS%4R!#6C+!$EY$!$B|'4SO1S4TQ4R!#WO'4T!sO$!{7:2zQ1Tg01bNS4Uf2Q15O2S4VQ!y/$g01bkS4W!u&&Q!u&0P!{R,!u&-NO3S4XQ15fMfLfKO7S4Yg01dHS4ZO2!y5$efS4[!tD%gBS4!$E6$<O1S4]g01h`S4^Q4YO1O2!tl+j<S4_g01jZS4`Q4UQ1Bf3Q1aO!u#%O1Q4Ug01k8S4af0O!v6+!s%/!$LX'!s5+E!$Jb$4b!vv%!s$5S4cO2S4dO2Q1]Q4Wg01lWS4eg01n6S4f!v6&R!v60Q!v>,!v6-OO3S4gQ15fNfMfLO7S4hg01oUS4iQ4iQ2zg0216S4j!uA$22VS4kg0245S4lQ4PQ4hO1S4m!te%n!wn&og025RS4pQ4m!#wi$4mn!#89&20000g0273S4qQ15Q2{Q15!td+4S4rO2S4sQ4qg028SS4tQ4OQ4sO1O1g02:2S4u!sX$Z!uT$BQ!v{7Q!vK,vO2!sR,1J!sU+IO2S4wQ!sF%!#H4,4xO4!y&%2:RS4y!#CF$g02<5S4z!xE$!xo&2=SS4{!xg,7!{V%!xl%Q!y%&NQ1Og02>0S4|g02>PS4}Q1I!#]i$IO2Q4wO!#U;+2O1S4~!xH$g02@2S50Q4eQ4hf0O2S51g02ANS52!tU,!t6&4}Q1Kf0!tw$C:S53!sq$54Q1]Q50Q!s`$DYS55!s`/{g02FGS56Q1HQ1O!sk%g02FdS57!sv&S58!tx&S59O2S5:Q4_!tC$oO1Q56Q4nQ59O2!#_O$!t;$!u#$Q58!t[$HGS5;!tC$1]!s@$Wg02J2S5<Q4fQ4hg02KPS5=g02M1S5>Q2zQ4jQ4oQ!yV%59!yV6Q4|!w5'!sG$S5?!v^'2g02NQ!yo'!xF'S5@!}o%4E!wv%Q4aQ58!yM&8Q1>!yC$5A!x+'1_g02P3S5B!tH1S5CO2Q4y!sc$S5DO2O1!sH0!s4K101g02QQS5EQ51O1i2Y1b!#8s'21112Y1012Y!sh1!#8K/XQ1a!#5$&!$Iz6!s-$2Q2yg02S2S5FQ4^!~|&N!~|0M!#8@+!~|-KO3S5GQ15fJfIfHO7S5HO1S5I!#87$5Fg02TNS5Jg02UjS5KQ5G!}Z$WDS5LQ3y!s6$!vn&5!s%%O5Q5!$'V%5FQ5JQ5K!tX0N!t`,!tX-LO3S5MO1S5NQ!t$&M!t$&S5O!t'-S5PQ5F!#A_<[!s+$\Q4]!$4>$!{n%_!}c'BQ4T!#Go$5Q!}E'5RQ4dO2S5S!#6m$!{'$!#6c&S!u30R!#6k+!u3-PO3S5TQ15fOfNfMO7S5UQ!#6^&!{R$UQ4kQ!#6O$5UO1S5V!zL%W!uX&XQ4pQ5V!#6J$5V!{r3rO2S5YQ4qQ!#6&$5Y!se%ZQ!#6$$!#5$&Q!#4{&Q!#4v-Q!#4q&!ur$!#4r&S5[!tK&\Q4~O2S5]!~<,5U!~x%^Q!#48/!#3t+^Q!#3o1Q!#3='5XO1S5_Q56Q5W!#3@55UQ58O2Q!#3;1Q!#36$5UQ5=Q!#3+'!v8+59!v87!~t-Q!~_$!}s$!}kaS5`Q5EQ5^O1S5a!}g7!}Y0gQ1a!#<K&O1S5b!}\:YQ3{Q4[g02Wa!{}$!{O$5O!#?5%!{J%!zW$cQ1OQ4|Q5KQ5M!wj&d!#9i%!s<+!sV%!x;,e!#7j%O2Q4]O5O1!{q$!|4?f2Q5`Q!uX:!u=<X!#W\%5d!#3&$!~0$5d!#C}&fO!#C|CQ4_Q5R!{z$!v#%KQ5TO1S5f!v/$!~[%T!#3]'!v1$gQ!v4'!#DZ%!v$'TQ!up3S5hO1S5iQ4c!z6'!~1+!}M%!|X%!|K+!#>y'5iQ!#?235i!#;`%j!#?-3!}%+Q5h!}&85\!#>a-Q4|Q4}Q1IQ5h!u$&Q5jO!#>X/!|53hO2S5kQ!#>L:!sp%!#>H$!}O'k!}O5!#>;/Q57!s`'S5l!tW&S5mO2!w^$!}m+m!}m7l!}mUm!}m31!#=s1!t7$!}z0!#=[2lO1Q!#=N-Q!#=I2!wL&lO1!~V210!s4N!~4/5TQ1a!#7t&O1S5n!#<j=!{u$KQ4J!zJ$S5o!|$/o!|$a!#9s-S!#9{+!#9s,QO3S5pO1S5q!|N-p!|N1r!|N,S!|N'f!|E2sO1S5t!|E7!#;P$TQ5pQ15fPfOfNO7S5u!#;&<uO1S5v!#:C$w!#4q%x!y%$v!#;&%v!#;&7y!#;&,y!se%z!}]4t!}]6t!{-&{!}]?s!}]Qs!}]+{!}]>u!sO$S5|!}]>s!}]4|!}]J!t%$}!}]+~!}]%4`Q5xO1S60!}e$wQ5~!}e4uQ!s^$!}e:u!}e1!wb'!t/$!wb0!}e3~!}eD}!}eJ}!}enpQ1a!zW'O1S6!#GQ<!#qA&fPQ3rO2!}JMf2!#9H7!{k$!zv%!zi4f2!zh4!}'&S62!zg?JQ5qQ!}k$f!}T&63!zzP63!zz'62!zz@63O2S64!zz=!sp$!zz064!zzI!t%%5!zz'66!zz%!zr+66!zr6!sV$!zrQ!t#$!zr?!t7%!zr?65!zrI65!zrb!zW>!#9>%QO!#_J'5Q5Q!$7^+5!ziH4`Q4VO1S67!uT$OfTQ3TO2S68!#8#<U!#9\/T!#9d+!#9\,RO3S69Q15fQfPfOO7S6:!#8M;6:O1S6;O1O1S6<!#8M$6=Q4pQ6;!#8M$6;!#8M66>!#8M+6>O1O1!#8J268!#8J468!yw&?!|aBKQ69O1!#;k+!s4$!#;k'Q5c!t,$!||$@!||Q@!||+?!||&S6A!}#&S6B!{J/6:!sU$S6C!}&&S6D!},7@!},4C!},J!t+$E!},+F!#9%'6=!#Zn$6<Q6F!}236:Q!s[$!}296:!}20!x;+!t+$!x;0!}23F!}2DE!}2JE!}2ES6G!#9%J69Q1a!{3'O1S6H!}PC[O!#it-!y`$[!}U,!s9&!}ZE{Q4V!#?W9!#Cx3U!}J,!}B-SO3S6I!{00I!{031OfUQ3WO2S6J!{:&K!zc'1JQ6J!#D&&!zk%L!#8l5!~{%VQ6IQ15fRfQfPO7S6MQ6KO2S6N!#9&=K!z{4N!z{J!t%$O!z{+P!z{+!#3f/MO1S6Q!#3f$!$rR%6S!{C&RQ6P!{C4MQ!s{$!{C:M!{C1S!{C$Q!sn$Q6Q!{C>P!{CDO!{CJO!#9OR!{20IQ1a!wh'!#a]<g02Y=S6T!z67fQ!#Sj&fRQ3QO2S6U!#VG$!yK-U!yK1V!uK$g02Y_S6W!|&&!s<%3Q4U!s1&2O2!{R:!#@q%Q1OfSQ3!sy$X!zj&Y!tE/X!x{&ZO!#@X,S6[Q2zQ!tF,!$Tj$!}4C`f3!zS+!{J+Y!}'0X!s-&W!}'0VO3S6\Q15fUfTfSO7S6]!#9L&\!}B0\!}B6XQ3^O2S6^!uV&_O2S6`!#8P'a!|S7!sJ$b!|V2`!|VJ!sc$c!|V+d!|V9]O1S6e!|V%f!vu&g!|V&fQ6d!|V4]Q!s{$!|V:]!|V1g!|V$e!sn$Q6e!|V>d!|VDc!|VJc!#8sFh!|Y>\Q1a!xQ'O1S6i!|\5!%>_'!#65$3S6jQ6T!wF'!#7k3V!#7s+!yf-TO3S6k!yO0k!yO6VQ3ZO2S6l!yO&mO2S6n!y'$!{b-!s7$!}&%!sB%!}&%!t`;W!th,!t`-UO3S6o!t`0o!t`&S6p!tc/WQ3\O2S6q!tc&r!#8=%!}G1!zy$!}GY]!t}0\!s-&[!t}0ZO3S6sQ15fYfXfWO7S6t!}G's!u<0s!vv6\Q1Pf[!$7C$6uO2S6v!uC&wO2!|r&S6x!|uCwO2S6y!|u+z!|u9tO1S6{!|u%|!vo&}!|u&|Q6z!|u4tQ!s{$!|u:t!|u1}!|u${!sn$Q6{!|u>z!|uDy!|uJy!|u7S6~!|g>sQ1a!wq'O1S70!|g>!zw;Y!#7I+!xx-WO3S71!xa/!s4$!xa3YQ1P!$V]&72O2S73!xa%74!z~%3S75!$B2&!x&'!zN%[!tT0Z!t\,!tT-XO3S76Q15fWfVfUO7!$$,%77O!#Df'HQ77!#Da+HQ!#D\F!#[^8!v94^!s-&]!tc0\O3S78!v908!v96^Q1P!$r]&79O2S7:!v9&;O2S7<!{G'7=!#Tr%7Q56f2Q7=!zy3!vN%_Q78Q15f[fZfYO7S7>Q!sk$!{797>!{704VQ4pQ4PQ7>O1S7?!t4$Q7?!{?=!tU%!{??7<!{?I7<!{?7!{-/78Q1a!uO'O1S7@!#\YCQ1xf[Q4]O2S7AQ1PfZ!s3$O2S7B!xqXJg02ZBS7CQ7;O1S7Dg02[_S7E!s6&Fg02]>S7G!s6&Hf2Q5LQ4]!$s\$7IO5S7J!xC+!s:$L!#4g&uO1Q7L!xD17>Q!sV$!x-B7?!w\0K!w\?f2!wVHJ!wV8!w;D7A!vwP!#_|&7MO2S7N!v%0N!v%45JQ7DQ7FQ7H!xL&^!xL&O!|V%!xL'PQ!w1%Q!vYTM!{7@7P!vZHQ!vZY1xf[g02^]S7RQ1a!yJ&SO2S7T!vb'!sL$\!u_$f!#7o&!#S/&7TO2Q1Jf[!s`&Ug02_:!s5$!$bN%6ufZO2S7!$j@$!$PB%7VO!$bG379f\O!$ys8j!#Yx0wO!#JO,v!#Kn%S7W!t00W!t05!sh+7;!sh-7:!sh+!$kN%7YO2S7Z!$S=2!#Tm@]!#@O+!#7:,[O3S7[!#7:/[!#7:5]Q1P!%B`&7\O2S7]!#7:%^!tx/]!tx+_!$R[%!$Tp&7XQ!$Tp-!u@&O2Q7Y!$Tp0!s@&!$e75!uR>_!#9n+!uR-]O3S7`!uR0`O1S7a!uU4_Q1P!%Dr&7bO2S7c!#P~27c!uR+d!wL&eO2Q16Q7e!y&0Q1}Q!sI&!$fV5!u;>`!uC,!u;-^O3S7fO1S7g!u>-!s7$h!u>4`Q1P!%Fv&7iO2S7j!wm&k!uA/j!uA+!$Z/$S7m!zV%7m!~E&!$X7+!sI&!$g~2!u>>a!uF,!u>-_O3S7n!wS0n!z#6aQ1P!%1K&7oO2S7p!u8&q!u8/p!u8+r!u8&sQ!$Yu0!s?&!$iH2!u->b!u6,!u--`O3S7t!u-0t!u-6bQ1P!%Jv&7uO2S7!#I9%7!~k/7!~k,x!u-&yQ7x!{f,xQ!s?&!u$Hc!u0,!u$-aO3S7z!u$0z!u$6cQ1P!%L[&7{O2S7|!u$&}!u$/|!u$&!t}&~!tL$!${9&!%L|$fcO2S80!~P2!sH%!%5|$fdO2S81!~a081!~a'1N!s3'S82!~l1!s>&!$p}8!%&b%eO2S8!%@e$S84O!}J$84!}J4!sI&!$pz8g!u~%85ffO2S86!st&7!{}%87!{}4!sI&!$p}5!%aZ$S88fgO2S8!$`Z%8:!z^2!s?&!$q$5i!sg&;fhO2S8<!sg&=Q8<!y?/!s?&!sa0j!sa&>fiO!${<5jO2S8?Q16!sO+@!vr'KO2S8Afd!sP&lO2S8BQ16f!%c'$S8!wG,fo!w&$fo!s@$Q8Afi!s?&!$e?$f!%6i%!$aa1g02_cS8D!zg$!$akGQ2tQ2u!$af&KO2!$aPAQ8Af!$_y$7S8EpB!$|B~!$|B{7AQ7UO3!#@M%6|O!#Nn,6|O3g02`AS8FQ2z!#HY+1x!#Co%S8G!#3h&8HQ4u!s_$!xp%A!sX%!u[%Q4uO3Q14f1f!sR$I!yn'4f0f1!tB%!sU%2!s5$4u!z9'S8JQ8I!sF,3f2!sF0g02`]!t3%f0!vj00!w8-!$pB%S8K!tp&8JpB1!s>$1!s>$Lf0!uR&7O!uH$S8M!#BF%7bf!u`$N!{G&!{#$8NO!#C74of_O2S8!%20$S8P!#C=0g02a=S8Qf_!vY$Q3F!sd&!vg%R!sr'xfa!s9&S!#C~47!$o9/7l!tT/7y!sV3t!sq&!%c1+4]!~v$S8TO1S8!$s}%fb!#6$%4]Q1xfb!tM&VO2Q1N!s5&!%<g0!s:%Q!%bq$!sT%W!#60-fc!s<&X!sL%8X!sk&!#5v'!sH&Q16!tb&2S8!%^^$!s7%Nfd!si&Z!ue%8Z!#5k2!sH&Q8T!#He+e!s|&!%=@/e!sN3Nff!s9$ff!#58,!s:&S8[!sJ&g!s6&\Q!#9z'!#;c=h!s-&g!#;c/fO3S8]!#;c-!s4$!#;c2hQ8!ux$!#jA$O!#;V+8^!#;V-!#;4/!tZ>i!tb,!tZ-gO3S8_!tZ0_!tZ6iQ88O2S8`!tZ4`!~J+a!#<I0a!#;D%Q1N!s3,!#<F/!s;%!#H4Pj!uD,!u<-hO3S8b!u<0b!u<6jQ8;O2S8!#H#38!#H#'8!#H#%8!#H#%8!#H#48!#H#Vk!u6,!u--iO3S8f!u-0f!u-6kQ8>O2S8g!u-4g!u-+h!u-&iO!|$%i!#>m4h!#>+2!#GlBl!u3,!u'-jO3S8j!u'0j!u'6lQ1PfkQ1!%zA$8k!u24k!u2+!#4n&!#@'0!#Ik3!w&Cm!u,,!t}-kO3S8m!t}0m!t}6mQ1Pfl!t}+n!t}4n!t}+!%OR%8o!#AA/!s<%S8p!tzHn!u&,!tz-lO3S8q!tz0q!tz6nQ1P!#AK%O2S8r!tz4r!tz+!%#+%8t!#4^+1P!#Am%f!%FM'!#GW1p!sE%oO2S8u!~41u!~4/u!~47u!~4;1Pfq!t#%pO2S8v!th&wO!|w%w!|w5v!|w;1P!#Cg%fqO2S8!#L6%8y!{b&y!{b5x!{b81Pfs!sn%rO2S8z!zF8z!zF81Pft!sa%sO2S8{!y&&{!y&0!s<%S8|!s^0u!s^%tO2S8}!sH&!#LB$!#F\&u!v2$!sO&!s:$Of@!xM&HO2S90fo!sQ&!v]%fx!sQ&!sh'z!s=%z!sh/D!sh/1ft!sQ&|!sQ%}!td%Nf1O1Q8RQ!%s3'92p-0p-0!tp$!s%5ZQ2ag02anS93g02bZS94Q11g02cCS95Q11Q3~Q3~Q41O1O1O2Q!sF$Q!sA%41O2S96!s4'0O2S97O3O3g02clS98O!#I;'O3!#I=,dXS99!sm$!s+$!#II%f2Q!%ti$5O2O4f!sD'!s+/!sF%7O2f7!s\'O4f4!s2-3!sz27!sZ&6O2O4O4O4!%<ZC!s=8g02e6S9:!%tM[RO2S9;Q4AQ2t!#KL%O6!%=l+!sh?4>!wX%eZS9<!sy$!%vi$!$ye%2S9=Q2pO3!s>'E!s>+>O3Q4A!sg%Q!sb%9;!sM&4bO2!sZ,8!&C'+O2S9?O3!ts'8Q!%wCB!%wZVtQ2n!v9&4]O2S9!%1'+!t<'w!s}Yu!uI'GO2S9A!s}&g02f=S9B!sc7f9O6!u_^!y'W9@!xxX9=!x=4@Q2mO3Q9A!wxO!vb@m!ti$!y:%SO2S9C!wa4!s}V9?!uh0!srD!xl9!x/::O6!tLBC!#U^,M!#U^'!uJb!z,%9>!uJ4!~+DQ2m!t\'IO2S9DO3!to-H!to,8!s$/!%:/@i2Z4__x!#od$Zi2[4__x!#o2$[i2\4__x!%|W$\i2]4__x!s^%]i2^4__x!%}O$^i2_4__x!%:C$_i2`4__p!&#^$`i2a4__p!t0%aS9E!#9Q>2>g02faS9F!#<A&!#@2,!&#w$f3O2!#@/'f7!&1v$!#<q'!#Q6,!sB$9!#>Q'8TQ!s|1f4!sm&4]f3O2f!%tv/!sG$3f!%HR'f8Q!$;a$3f=Q14f8!%mc'!t9$8!#<`'7!#<`+!sr%!s+J126!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$aS9Gf0!#BN&Jp+01A!#_8$9H!#=v$H!#5}%If;fHf:Q9Hp+01@!sP$fIf@fMfNfTfgfif7O!%eZ$!%Zx-!%fl~!%fl~!%flC!s@%!%@^$2zQ4uQ8H!$,i$!s4%2z!#{}Cf2!#{g,f!$+/7bQ7nQ15f^f]f\O7S9JQ5JQ7CQ7qO1Q7E!s-&G!s-%1OQ8SQ1Pf`!w{$O2S9K!#|%$9L!#|%'S9M!#|+29J!#|+%4PQ9JO1!#|1-!sz&IO!tn&!#|9+S9N!#|</9K!#|<F9LO1S9O!tX%P!$+N=nQ1a!un'O1S9QO!$wv:!#b0$!$#R,!#b;$8MO2S9RO2S9S!wf$KQ!#`&,1x!#^{%S9T!|}&!#`1$if^O2S9!%gI%!|$%9UO!#`14uf`O2S9!#|k$S9WO2S9X!}H/Q8Q!wP&Q3LQ!#_|'8V!#_r5r!t=/7r!t=/7~!#_r4!#^s%!#_\'cQ!#_\-!#^p%9YO2Q8X!#_U0!#^j%!#_J-!#^U$6Q8!$/v&!sT'}!#^U'!#_50!#^C$S9!#_5%9!#_54!#^e28[!#_-1f!sG3\fg!#_#-!#^o$!|B$Nfh!s3,t!#[F+!#Q3&8d!#Pz0!#Y^$O2Q8e!#Pr1!#Yx&!#Pr,!#XG$6Q8i!#PV4h!#PV7!#V_%S9[!ut&[!#PE4!#W&28p!#P+2o!sH3tQ8s!#Ok/!%c3&!#UlEo!#Ut+!#Ul,mO3S9!$M%/9!$M%6oQ1Pfn!#Ul&9]!#Ul29!$%P&!t^,t!#T]+!wK+v!wK1v!wK+w!wK2v!wK6y!wK&y!wK5x!wK9!#Sd$S9^!wK&^!wK5!#T/28|!wK3{!sH3~Q8}!wK0}!wK21Pfv!#?$$uO!#tT5v!u>$!sI&Q90f!&G,&x!s?%y!#Su1{!s=%!&U%$Q91fu!s?&}!s?%~!#Sc-92Q9EQ!#=F3B!#=F%_O2Q!#=<+_p+01A!sF$!#=<'Ufhfj!#=<~!#=<~!#=<j9SO3Q8F!w}$BQ1OQ9TQ1P!$90%O!$;S$S9`Q15g02g>f_f^fYfXfVO5!%Wc+5Q9`!$m$VuO1Q4uO2S9a!#>$2dQ7zQ15f`f_f^O7S9b!#>$&}!#>$%}!#>$%}!#=+$9YQ1P!#p`'!#=}%!$Uk<9b!#=z,b!#=z39Y!#=z7!#=w&V!#=g=c!$C1CzQ1a!uO'O!$^U>h\S9d!vf?!vV5cQ7tQ15!wn$]O7S9e!vV'w!vV&w!vV&w!#@\%VQ1P!#t{%!vV+f!#AU,g!vY4e!vY-e!#AU4V!#AU9hQ1_!vB&fO1S9i!vEBtQ1a!u>'O1S9j!vH3g02i6S9kfa!t0&lQ9d!vD9!#Ck-9N!tW%!#BT$!tO:Q9kfb!xb%!#BY1!tT'g02jXS9mQ11Q4jQ9mQ4ig02l6S9ng02mVS9oQ4HQ15Q4T!{|$5!vH21x!#AF%S9!$4t'9q!sQ&15O9g02o4Q1H!s9+Q4ug030RS9rO6S9sg031l!sD+g033JS9t!t/&5O5S9ug033hg035FS9vQ15O1Q!s-'!s^-6f!tg'O7S9wg038@!tD,15Q9rQ!tB%x!tk&7!v;$f6i2b1ii2c5s_hdri2d5s_wini2e5s_curi2f5s_tabi2g5s_bldi2h6s_holdi2i6s_bitsn0112b00017012c12d12e12f12g12h12if3i2j6h_modei2k6h_lasti2l6h_wrapi2m:h_havedicti2n7h_flagsi2o6h_dmaxi2p7h_checki2q7h_totali2r6h_head!tR,9012j12k12l12m12n12o12p12q12rS9yQ2yQ1TQ1]g039^Q9nQ9oQ1_Q!xY/9yQ5!va&O9Q9sQ9uQ9wQ!v^-9l!}Q$gQ5LQ7h!#?j$1a!sE&5g03;=f]f\Q5Lf[f\O2O3Q7hf[g03<Y!zG$2!~jBaQ7fQ15f]f\f[O7S9z!~j'k!~j&k!~j&k!#5L%pQ1P!#I~%O2S9{!~m&|!#6E<z!~j-zO1Q9q!#601!~R+|!#5n>^Q1_Q9yO2Q9l!u+$a!u+'O1O3eO4O4!#9IA9aQ!#4Y-9h!#7R%2{!#7R9!#4-7!#3k4O2eQ1BQ9{Q5AO2f0O!&V5$R!t]FMQ!#O83!#Nu6e!$OwD4uQ9aO2!syM!tr&9R!u#,!s+%i2s4HCs!&[^$sQ1BQ7BQ5L!#4H/KO2!~l+2S9}O2g03>2f[fZfUfTO4O6!$UsM!%6=%!z7%^O1S9~!z:$^O1S:0!z=$!s1$!#93$GQ1P!$O$%O2S:!#:/%:3O1Q9!%8~':4O2S:5!#?,-:!z1%!{h2^Q7[Q15fZfYfXO7S:6Q:3!#:z+:7!{63:6!{6,:6O1S:8!v9/:4!#>P:UQ1BQ:!$V;AS:9!{s%:3O1S::!#;GA[Q1a!u1'O1S:;!yRX!$ZD1:!%6A&S:<O2S:=!vd0!$]H$!v6>!v-2<!v-4!uY$!uQ8!u6:JQ1Of[Q1P!&;L&:>O2S:?!zF$g03?P!z7Z4!$f+&9~Q:0Q:1Q1JQ4a!z,$!{K%5Lg03@m!s8,O5S:!%/[&S:AO2S:B!v>0B!y|1:6Q!sV$!#5s8!vS;A!y[@4aQ:@!$aMH:@!#6R7!y?i!$fP$7^O2S:C!v2+DO2S:E!v20E!}a%F!v51C!|u-G!v8K!t+$H!v;BC!v;CS:I!v>&CO1S:J!vAj:FQ!u@>!$gK%uQ4pQ:8!uA$Q:8!tE00Q!uR4!tx$!tpN!$lo1\!#XF/[!s-&Z!#XF/YO3S:KQ15fXfWfV!$lo&!#:hE6~Q!$ou6!yaD`Q2{O1Q6xQ!$q03!sv8i2t2E!$HH$t!%oI$uQ75O1g03BLS:L!t>E!zG$!t>Kf0!$b0&N!$ii%S:M!s{'1f0Q53!s[&!&]-'BfZ!&kY%!sL&Q1N!$jZ%!$bF+S:N!t#/7SO2Q:N!$I5%:MO2!sn$g03BkQ1KO1O2g03CIfZ!$b`+:>fYO2S:!&Q0/:!&Q057\f[O!$b`F!#^\$:K!#^6-!s4$15O2S:P!#^9':?!#^$2:?!#K[&:Q!t^0Q!t^2!$`q%S:R!tZ3tQ!$cq&!$a5+_Q!#^X-!sb+!vL$R!$a81_!#^[-7ZQ16Q7Y!#^S3!$a_'!#^S,!$_y$4Q7eQ!#^H2!$_y'!$44,7!$;C7!$^04N!#hi'7r!sP+7s!uO$!&:z$!$8'&!&gY$fbO2S:T!uz280!uz0!$Y#%S:UO!$7x$!s6'V!#ab10!v,/!#ab%2O!#ab$2!v54!$Y$'!v5-!$Xd$4Q84!v54!$Xd'!v5-!$X&&!#a_1!$X@3N!$Wk'89!sP+8:!ub$=!sH$!#`q&!#h-$!$X$%Q8Afc!s?&k!s?%l!#aI1n!s=%n!sV+h!s?&p!s?%!$:j$Q!$U;~!$U;zIfD!$UB':MQ53O3e!#_k$fZQ1P!&K/%O2S:WQ!#HS%ClfZfYfTfS!#AB$!wD%B!%_>+76!$`|/6O!#iW1:W!~D$S:X!#Gw&!tE&!sp$!#DP%X!s='O!#\{&tf0O1i2u1en11212Y12L01!%jx$u1112X!uO$Y!v,%!#8nJaQ!%4a3!%4F6ei2v2EF!s5$v!#8n&6jO1Q!#8iL!t9J!#8i&fVQ!#88,!#6O$f0!#5p'6q!#AD%YO2!|//!$t\+fU!sg6W!s\$!&%w$!s[7Q1PfVQ!$u4%!#mz%!sk0f0!&Qa$!sc1f=Q4|f!#_\$g03EK!s2$!&cS&\fUO2S:Z!s\&!#7h$ZO!#9H42fWO!$u&GrO!#8r%:YO2S:[!t$0[O!$tz=4O!$gu,3!#9T'\!#5E%]!#954!tG0_!se-6!$T+9:\!#6Y/!t&&O2Q:]!#6K0!s@&!$RV>!{o$!#;T'W!t~+^!t~&!t^$6Q:_!vT0Q1}Q!sI&!#q]2!#<6%S:`!vO%:`!#7+3!#<Y&!#:;/W!xa/!#7+&!#<H'!sP':RQ7_!sH+:!{v$7!#DM$tQ!#}W&!#9z+O!#9z0O!vG'8P!#9l1O!vG/9XQ16Q9W!ui4!#~7%!$JE57{faO2S:!#zG$S:!'VN%:b!us5a!us5!#<'&!us1!#<A'!us+VQ80!us,!}5$8!#t<&3MQ3J!xR'!}o$cf_!#9>%g!x3$!$kr%Q13Q8?Q8@Q:cfdQ8BQ8C!$i42Q!$i/U9D!$i#B:c!$i#&!#:g~!#:gxJQ6l!vv&dg03F4fVfUfPfO!#:C$BQ6l!#\Q2!|c$!#\Q':eO2g03GQ!s_1!#6</!%=a&mO1Q:!%{b&Q:dO!#5f,e!sZ3!#3?%m!sU:!#:~'vf0O1!#:yf{Q4uQ6BO2Q6DQ!%ZT2Q!%Z'6eQ5[!#b4K!#S}$2{O1Q4UQ6X!%l%S!sZ$!%bH/6Z!%b==6!&C~$!%ag86[O!%k=3YO2S:f!%Y9=YO!%Y91:f!%OaI!t%$g!x8&S:hO!%k=0:hO!$8A15uQ!sV$!%k=P!t#$!%k=>!t7%Q!#WH>g!#Z]IgO!%k=teQ5Q!yf/OQ4|fP!tX%4|f!$pQ$!|}$I1!|y$2!#_;D!%}U1!%YK+Q4|fR!t&+Q!#=%&!#E9$iO1S:j!&--T:j!%j'4:!%-#$S:k!zl>:iO!%iUN:i!~u+k!~u-!&--4:iO2S:l!{<=!sp$!{<1l!{<I!t%%!#4N&S:nO!&--0:n!{<4UQ!sV$!{<:!&--9!t#$!&-->!t7%!{<@m!{<Jm!{<b!&,k6eQ5KQ4XQ5e!#q:/!&,u$15!s;04\Q4]Q5P!{K$JM!s3$NQ!&Ad%j!&f$&S:!$`J%Q3pO!#F2,3u!#E\0S:pQ1t!&fG':q!&gr,t!#Ay+3vO2!sb$!#?j&S:rQ1y!&u#':s!&gp0!$4p$Q3x!#B#/S:tQ1}!&fM&S:u!#B,/4!'5%%4!'5%0S:vQ21Q!&fj&:w!$e623Tf!s?$x!#B$2S:yQ22Q!s?&S:z!$e523WfSO2S:!$8$%:!$e-'S:|Q1xQ!s?&S:}!sZ-Z!&gK$!s>$!$e#0UO2S;0Q!&g\$16Q1I!$?p%4Q4!%E5';1fOQ3_Q3b!s_,ZO2S;2Q3dQ;1fTQ2TQ3E!#BvD!$\gU9DQ2nQ!$][,!$[CA2u!sS,!#Cd=;1!#Cd/!&gZ~!&gZ=Q:oQ:pQ:qQ:rQ:sQ:tQ:uQ:vQ:wQ:yQ:zQ:|Q!x9%!x#+!wu&4Q1aQ6pO2!wb/!wX%!sB%:PO2!w`,!#99$ZQ2aQ93!$h8$g03Ke!s-%LN!v\$!$,~$O2Q96O3!$h]/3~Q4!&H~$!$hT$Q!$hO8!$g~;2O2f2!$gr,!s2/!y>+!$ghE!$_ED!$[K$4?!$c2&;O2S;3!$`Q'!$]+e;3!$]+P?Q2ug03Lo!ts&2t!$b/,!$\iB!s+$ZQ!#>A+!&|P'f1O2O3Q3!$Ac$aQ5L!&EH%!#6+0!$Y+-f0Q3yf]O1Q7afDfEO4!{i~!{iJO6O6!&Ub+O!&Jg$fKfJfIO7S;4O1S;5!#H]Lu!&eo$Q4WQ4KQ!&e%$!&Sr-Q4^Q4K!{0$!sX%!&SR14Y!&,C;4YO1S;6O1O1S;!%>t$S;8Q4pQ;6!#nJ$;6!#<m0!&,C$;9!&,C+;9!&,C,!&RkA!&RE-4Yf0O2S;:!&RE9;:!&RE<;8!$V0$;7!&^\6Y!&RB>4Y!#@K/!ud+59!ud7!&RBvQ5EQ;:!sf$!&\}B!&n/6eQ4NQ4OQ4PQ5H!#veK!vb&U!sc,;4!sc%!#H$%!yy';4!yy7;5!yt+!%kj'1B!ss,4KO1S;!&3|$;<!$8u%!x+%!&ji+!zN'K!zN9!se'=!zF&>!w`$!&4c%;!&4c7;?!zF-?!zFM!&Z3';<!#Ux+!v#&~!yb0!&e|$;@!zc;@!zc>>!zc&=!zc7K!zc@K!zc1!v%'!zc%;!zc~!zc0@!zcH!&D:-MQ1a!#5@&O1S;AO!#}pM!&|J$;4O2Q!s_7S;BeQ;BeQ4FQ4Q!{\H!+25$5H!w@%!tt+GQ1a!&eL&!$LJ6ei2w4Hlen!t,$wi2x2H!'8}$xi2y4HCH!#]a$y!s+%i2z6HCINF!#8`$zi2{3HC!#8y${i2|2_!#:#$|!s+$y!#9_11!#:,1R!s+$z!sL+1!sL>{!sL=i2}3HFD!sM$}i2~3HOK!s3$~i303Hb1pB0130i313Hb!sz$31i323cap!s3$2i333put!s3$3i344obuf!s4$4i354res!sB%5i362!su&6i372!st&!#<q$2o").
Qed.

(* ==========================================================================
   1.  The selection heads — LANDED (train g1-gap7, closed 2026-08-22
).  The frozen Props live in-tree as
       GtBodySelect.{ZrBodySelect, ZrBodySelectHead0} (STRICT round-3
       texts, freeze lineage /
       ; ZrBodySelect carries the h_check/h_total
       conjuncts adopted at — it is the former local
       ZrBodySelectC copy VERBATIM, and ZrBodySelectHead0 the former
       local Head0 copy VERBATIM, both token-checked against the landed
       file at this edit) and the head proofs in
       BsAsm.{zr_body_select_holds, zr_body_select_head0_holds}.  The
       local provenance copies (incl. the PRE-re-freeze LAX
       ZrBodySelect) and the Section-Variable rows are DELETED — each
       wrapper poses the landed proof at its use site.
   ========================================================================== *)

(* ==========================================================================
   2.  The wrappers.
   ========================================================================== *)

(* Henough Hypothesis REMOVED — DISCHARGED: the freeze's ENOUGH residue
   (EnoughFits_STMT, the r4 lens_capped text, tree pin ) LANDED
   as EnoughFitsB14.enough_fits_capped_final in window g6-enoughfits
   (18 pure ADDs, FULLLOAD 1239; B14 pin —
   UNCONDITIONAL, Qed, PA closed, zero axioms), completing the g6
   commission recorded in the r4 addendum.  The
   three derivation sites consume the theorem BY TREE NAME. *)

(* Hrawlen Hypothesis REMOVED — DISCHARGED: g6's ZReproG6RawLen.hrawlen
   (landed in window q7-amend11 at the pin) proves the verbatim
   statement, and the wrapper consumes it in-proof at the use site.  The
   pump needs [zlen enc <= 4294967290] twice (ReachSt's avail_in
   ceiling; the entry band's budget) — both flow from the one [Hlen]. *)

(** STRICT-SUPPLY ROWS — RETIRED (were the three F-family interim
    Hypotheses Hrawstrict/Hzlstrict/Hgzstrict, freeze
): q5's stage-2 LANDED
    ZREmitDecode.{raw,zlib,gzip}_body_strict (), each of shape
      build_accepts_of_kraft_STMT -> EnoughFits_STMT -> <row text>
    with <row text> VERBATIM the retired rows' statements (verified
    token-identical at this edit), and
    Gap7Bridge.build_accepts_of_kraft_holds () closes the
    first premise.  Each wrapper now DERIVES its row in-proof from the
    landed pair applied to the landed
    EnoughFitsB14.enough_fits_capped_final — same in-context names,
    same consumption shapes. *)


(* --------------------------------------------------------------------------
   The zlib wrapper — CLOSED composition against the landed strict
   head (h_check/h_total conjuncts + the round-3 STRICT decode premise,
   lineage); the supply side is FULLY LANDED:
     [HselC]     — the selection head, posed in-proof from the LANDED
                   BsAsm.zr_body_select_holds : GtBodySelect.ZrBodySelect
                   (== the former local ZrBodySelectC, verbatim);
     [Hzlstrict] — DERIVED in-proof (was INTERIM): the landed
                   ZREmitDecode.zlib_body_strict () applied to
                   the landed bridge () + the landed
                   EnoughFitsB14.enough_fits_capped_final; subsumes
                   the lax ZREmitDecode.zlib_body_valid consumption
                   whole.
   Retired: [Hzltail] — CONSUMED from the LANDED Q6TailPos.zr_zl_tail_pos
   (q6 F5: ratified spelling + ONE nil-fixed-point premise, discharged
   at the entry-pinned h_check = adler32_z 0 true [] via
   Q6TailPos.adler32_z_nil_fix + adval_init);
   [Hzlfdict] — DISCHARGED, F2 landed DeclIface 4th clause
   (projected in-proof from the face's ZlibHeaderOk conjunct);
   [Hdecapp] — supplied by DecappStrict.dec_stream_from_strict_app;
   [Hzlpad] — folded into [Hzlstrict].
   -------------------------------------------------------------------------- *)

(* Variable HselC REMOVED (GAP7 finale): the head landed with the
   g1-gap7 train; the zlib and gzip wrappers pose
   BsAsm.zr_body_select_holds as [HselC] at their use sites. *)

(* Hdecapp Hypothesis REMOVED: supplied by the LANDED strict twin
   DecappStrict.dec_stream_from_strict_app (+ the same forced mod-8
   premise, discharged per call site by Decapp.bytes_bits_mod8 -- both
   T instances are bytes_bits of a trailer; the strict counterexample
   twin is machine-checked in DecappStrict). *)

(* Hzlfdict Hypothesis REMOVED — F2 ANSWERED the statement-level finding
   (ZlibHeaderOk carried no FDICT-clear clause; an FDICT-set header passed
   all three while the machine forked to M_DICTID/Z_NEED_DICT): DeclIface's
   ZlibHeaderOk now carries the 4th clause [Z.land (u8 b1) 32 = 0]
   (q5-emitter, landed 2026-08-21), and the wrapper projects it from the
   face's ZlibHeaderOk conjunct at the entry-step call site. *)

(* INTERIM STRICT-SUPPLY ROW (zlib) — RETIRED: landed as
   ZREmitDecode.zlib_body_strict (row text VERBATIM); derived in-proof
   below. *)


(* --------------------------------------------------------------------------
   The gzip wrapper.  The ENTRY is landed and positive
   (Q6GzipEntry.zr_gz_entry — the harness frame's header is the concrete
   [31;139;8;0;0;0;0;0;2;3], two composite steps to M_TYPE), so gzip
   carries exactly zlib's premise shape (supply FULLY LANDED):
     [Hgzstrict] — DERIVED in-proof (was INTERIM): the landed
                   ZREmitDecode.gzip_body_strict () applied to
                   the landed bridge () + the landed
                   EnoughFitsB14.enough_fits_capped_final; subsumes
                   the lax ZREmitDecode.gzip_body_valid consumption
                   whole.
   Retired: [Hgztail] — CONSUMED from the LANDED Q6TailPos.zr_gz_tail_pos
   (q6 F5: ratified spelling + ONE nil-fixed-point premise, discharged
   at the entry-pinned h_check = crc32_z 0 true 0 [] — a closed term in
   the crc word range — via Q6TailPos.crc32_z_nil_fix);
   [Hgzpad] — folded into [Hgzstrict].
   -------------------------------------------------------------------------- *)

(* INTERIM STRICT-SUPPLY ROW (gzip) — RETIRED: landed as
   ZREmitDecode.gzip_body_strict (row text VERBATIM); derived in-proof
   below. *)


(* fast-shadow: pure query elided (76.6s of the base lap; no proof-state or .vo effect): Set Printing Width 2000 *)
(* fast-shadow: pure query elided (76.6s of the base lap; no proof-state or .vo effect): Print Assumptions ZRepro_Pump_l1_raw_holds *)
(* fast-shadow: pure query elided (76.6s of the base lap; no proof-state or .vo effect): Print Assumptions ZRepro_Pump_default_zlib_holds *)
(* fast-shadow: pure query elided (76.6s of the base lap; no proof-state or .vo effect): Print Assumptions ZRepro_Pump_l9_gzip_holds *)

(* fast-shadow restore: importers of this file see the Zify default hook. *)
Ltac Zify.zify_pre_hook ::= idtac.
