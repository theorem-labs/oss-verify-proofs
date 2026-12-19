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
Ltac2 kr_t_Gap7WrappersD () := KReplay.lz_vm "#&D?I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate4Strm00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list00C!tjq4Base4zarr!tG25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!uD?1!s`>t!s`@2!sD=8positive!sKI3C9!vPb9DeclIfaceASymbolId!s8+<ZlibHeaderOk!va82eq!v`>4land!xBw2u8!v<G!wh=6shiftr!sF=modulo!sF<3add!sC=mul!vL:x00!}6z7InfStep!|St!t/'8inf_stepC8!z1cZReproL0C5zr_ic!swn3zrq!sud;Q6ZlibEntry6zr_zi0C!#4g:3appK!#5+@2!sFB1K!y$~tep01!v0p9!v0$st_t!u-z4Mode0<C!|P76eq_in!}1=9mod_smallC4!sI&9micromega9SatDivModCZ_mod_nonneg!s,&!sz<7div_mod!t_83not!~g=div!sC<=mod_pos_bou!uH>!sM$neg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL'I!v@5:ZM!s1';!tV%!xE$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#?I<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option!tZK3!vCF5!wn<8B!sJ&C!z?@CZ!sT$Checker_soundK!#?j:1!xe=bool00K!sFA1!tZA=!tZ0C!{U<4f!#4K54Znat5Nat2Z9is!#3t&!wQ<length!#@$<of_nat!#={q5Chunk4zlen!#5=78!#6v$_!ur7;ZifyClasses;rew_iff_rev!w9<3na!#;\>!sE$1!t7B5mkrel!tz9!tN%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!uj@0!~AE3!}WI1!#B1m8zlen_appI!#>,~!#F4z6q_mode!#@9~01!#H@~HEAD!t-z9inf_FLAGS!u7~_TIME!xK{inf_OS!v=~_EXLEN!t/~_EXTRA!wF~_NA!wF|;inf_COMMENT!{j~_HCRC!t-z:inf_DICTID!u8~!t0$!|s~_TYPE!v@~!t-$DO!t0~_STORE!#5@~_COPY_!wK~!t/$!u7~_TABL!~%~f_LENLEN!#6Nz<!vB%DE!t2~8!u=&!xV{7!t-&!{p~_LENEX!#34~_DIST!y^~!t-$!u9}!{r$MATCH!xS~_LI!u6~f_CHECK!y\~_LENGTH!y\~_DONE!wH~_B!#Fw{!t,$MEM!v<~_SYN!#@Bz6h_wrap!t+z5s_hdr!t'z4q_s!#d^=eqb!uL{q!#Om~Mode0=!#S#y2NB!#R}|inf_nb!x\}br!#^$;4andb!sD=neg!tftZBitsIn7br_hold!#3ezqset_br!t,~t_st!#:=zset_check!{6z6IStat!#[9|7w_wbits!#5v|win!wC~!u4x8Checksum7crc32_z!wC{h!yR%!#k6A2!~8z;br_initbits!#8;~02!#~P<orb!$,NAl!utz:br_bits_of!#7x{ba!#65r;!t&&Fast@MSG_HEADER!#GIw4Base:Z_DEFLAT!#Vns!uA/BMSG_UNKNOWN_METHOD!#A/<ltb!{x~drop!#3Zu!ud/?MSG_WINDOW_SIZ!#fp{qcheck!#6|~flag!#92z8set_dmax!#8+z9adler32_z!#5T~0:!$3y~tep02I!{ty2BR00K!t&}1!#4^v5zli!#ML>sub!wVz2NB!$A;=8eqb_spec!#zu;7reflec!$Hht!w:'5br_!#Bkt!#JE-ave!t,~n!$6l-!xG4pow!sC<?!$EX$_div_pow2!$6`?1!$;S;sym!#@;<ltb_ge!$;PBdiv!$;P0K!$/r?!$8g/!$37D5Psatz06!sOK2!tLN1!vS@!$4TF7!$'9D5!smF3!$Ie75False00!$'Sc=Gap7WrappersD>z!#R\$2_fdict!$5j9x!$$e{:zset_adler!$,%zIHdr!#86t!#?j&!#Qv%!$HFz!u4%!t+}Win!#:Fzzero!u-|Cu!$@1/!$Xf53!tJ|Tab!wX|6TblRef!wZztnon!#c~{IBld!u-y4Z_OK!#e#zOB!~{|2OB01I!}q~!$[G{!|o%!t+}Tab!t+~Bld00!$EQ;trans!tJz5InfSt!yg|!t,&1C5!#5O'!#5G%6IntDef!#Iw$!sE?ad!$Vz87f_equal!sb>!#]F&!t+>div!sE?mul!#@N{cinfo!t+r=!t++shr4!#Iq}bits!w]89False!$]=?4ones!sD<9land_!sI$!v:q?!v:+land15!#KcAl_mul_pow2!wj~r8!t'r@!u[0255!t-r<!t-+val!$M~m<!#wq$_pull!#MmK4!#L-=3Pol!$\oF4!u;d6!u;%8ZR_Input!#VN;!$\V&0!tAk:zr_deflate!$]sC1!tCk9ZR_Flush!$jweZREmitCloseL!t+%_Emitter_l9_gzip!z'$s!u2k@!vO,!$gx$!wr,5Lists7ListDef6Forall!wqm=ZR_FramedGzip!xooi!#<X$!syk>zr!w?&eader!s}k7zr_le32!svk;zr_crc_init!$~D~e=BodyDecodesT!#=Ed<!{Y%!sw%F!w/$body_strict!{T%!$fL<prod!zRf:Gap7S!t@$Fdec_stream_from!tW&!#M'sits:bytes_bitsK!uXA!#a#3Peano2lt!#9gjQ6W:zr_app_inj!t<23Nat!#EL$!#92%!~y%4List:!$hn$_app!#Ek8iff!#bt6!$i|,7inj_iff!$daA7!$gr%!$t|+!so$8!v%$Na!tt,!t8Bad!$mN83and!#j<4!sd-6inj_lt!u]85proj!~&l<ZR_MAX_INPUT!#@>q=zr!#88$_fit!#9>d:GtCrcChunk>!$,a%_at_val!yD72I!$mf83!xm$!#K<'!x`&9MorphismsDiff_impl_subrelation!t/7=!#:E$_f!s,$!#{gr!#w=&Thy5!}r$!#>/dQ6Gzip!%,2'gz0!szp7zr_gist!#9\ninf_c!v|u4Base8Z_FINISH!t'w<Z_STREAM_END!#{9}Args!#[|{!t/+!#;<ftInfTotalAreach_entry_fresh!zEp!#Bu$it_31!u+o;zlist_!}A%!w5y:g_avail_!$=z{;!t0'ou!$CJz8g_outbu!$8Ur9StepReach7!s+$S!u7{7inf_st!{YpI!#JF%_model_total_!{m$!u;r=DynTblOkHolds>!s4'!#O/%!vOy<g_state_nu!#7Os!|%-out!t0~e9g_in!t/$!$KB{nfRes!$KB{=!yz0!z|o9ExitJoin!}%~f_ctx!t,z5r_re!u2{3r_q!t%{q!$MB{8ob_slice!t-z4q_o!$_6{o_p!#:]{6h!|N$!w={set!t-~e6s!$\K~6!#V>$!yI{g!$\G|3g!$Vt|g_in!#@}t!t,'9g_next!#DA|:!t/&out!#;?}Ctx!%dQx7Z_BLO!$t~{7Z_TREE!$~rz7n_flushK!w@~tx!%B2nE<zr_c!u'$_ok!#Nwo;zr_gz!#O~$!#6~zinf_it!#jxe!u//=!u/%hdr_le!$J0z5br_w!#3lz6o_lef!#6|z5q!#P~}7w_w!$M@v!v8't_san!t+{5s_ta!$yn|!#Fu}6h_la!#`ze8W2Stream;br_haligned!s|d<Q6AsmSupportAz!t$,_bits0!#5ejQ6W!#iY$dy!#4e%!t#lA9br!#ry%!v+q?zr_!t%+_a!x0e<Decapp!#u$$J!#u$8_ap!#|ee!t7%?!#tx+_mod8!zAmAw2_!t'-!u&g5BsAsmD!y;'sele!#y_&!w?eGtBodyS!sz$<Zr!s3,!~Rz4q!#E]|7h!$it~e7w_wsize!u4}tot!$6RfGtDecPump=zlen_!#TU'!t#dQ6TailPos!$,:$_tail_pos!t$n?!#w;&nil_fix!#CK~loop!$m~~0M!#7rlI<!#EM&_ad!#:{qCzr!t$$loop_compose!#Jl}Res!$S{x>!#v-+RROR!yQ~_fue!#gk{!zY$eave!xTq<zr!{X$_uniq!#ATt!u$$_done_fin!%,5<snd!sC=f!$s-=8eqb_ref!&2z84True!%u>3!sB/!$g6z<!#jR%Init!%26r5Codec7z!#{%%!t'w;!#q-$!t/$!&6t8or!#Ymx:Z_NO_FLUSH!#5~jL0EC!$AH+!$Y-$f!$@RlC!$Ey%Pump!$Ev&".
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
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  Supply arithmetic: the deflateBound ceiling fits the u32 budget at
       the 64 MiB input cap, at every config.
   ========================================================================== *)

Lemma zr_bound_fits : forall wb n,
  0 <= n < 67108864 ->
  zr_deflate_bound wb n <= 4294967290.
Proof.
  intros wb n [Hn0 Hn].
  unfold zr_deflate_bound, zr_wraplen.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 12) with 4096.
  change (2 ^ 14) with 16384.
  change (2 ^ 25) with 33554432.
  assert (H12 : n / 4096 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (H14 : n / 16384 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (H25 : n / 33554432 <= n) by (apply Z.div_le_upper_bound; lia).
  destruct (wb <? 0); [lia | destruct (15 <? wb); lia].
Qed.

(** The raw-pump length reduction at q5's OPEN face — kept for
    provenance only: the bound landed first by the g6 route
    (ZReproG6RawLen.hrawlen, consumed at the wrapper's use site),
    so no proof consumes this lemma. *)
Lemma rawlen_from_face : ZRepro_Emitter_l1_raw ->
  forall x enc, ZR_Input x -> zr_deflate 1 (-15) x = Some enc ->
  zlen enc <= 4294967290.
Proof.
  intros HFace x enc Hx Hdef.
  destruct (HFace x Hx) as (enc' & Hdef' & Hbound & _ & _).
  rewrite Hdef in Hdef'. injection Hdef' as <-.
  assert (Hxr : 0 <= zlen x < 67108864)
    by (split; [unfold zlen; lia | exact (proj2 Hx)]).
  pose proof (zr_bound_fits (-15) (zlen x) Hxr). lia.
Qed.

(* ==========================================================================
   0b. The POSITIVE zlib header step (was the Hzlentry residue; DISCHARGED
       here).  FDICT-clear now rides ZlibHeaderOk clause 4 (F2 landed).
   ========================================================================== *)

(** Single-bit tests through division: both directions of
    [Z.land v (2^p) = 0  <->  (v / 2^p) mod 2 = 0] at [0 <= v]. *)
Lemma zr_land_pow2_of_div : forall v p,
  0 <= v -> 0 <= p ->
  (v / 2 ^ p) mod 2 = 0 ->
  Z.land v (2 ^ p) = 0.
Proof.
  intros v p Hv Hp Hb.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eqb_spec n p) as [->|Hne].
  - rewrite Z.pow2_bits_true by lia.
    rewrite andb_true_r.
    destruct (Z.testbit v p) eqn:E; [|reflexivity].
    apply Z.testbit_true in E; [|lia]. lia.
  - rewrite Z.pow2_bits_false by lia.
    apply andb_false_r.
Qed.

Lemma zr_div_of_land_pow2 : forall v p,
  0 <= v -> 0 <= p ->
  Z.land v (2 ^ p) = 0 ->
  (v / 2 ^ p) mod 2 = 0.
Proof.
  intros v p Hv Hp HL.
  pose proof (Z.mod_pos_bound (v / 2 ^ p) 2 ltac:(lia)) as HM.
  destruct (Z.eqb_spec ((v / 2 ^ p) mod 2) 1) as [E1|E1]; [|lia].
  exfalso.
  assert (ET : Z.testbit v p = true)
    by (apply Z.testbit_true; [lia | exact E1]).
  assert (EB : Z.testbit (Z.land v (2 ^ p)) p = true)
    by (rewrite Z.land_spec, ET, Z.pow2_bits_true by lia; reflexivity).
  rewrite HL, Z.bits_0 in EB. discriminate.
Qed.

(** The 2-byte LE hold, normalised. *)
Lemma zr_hold2_val : forall b0 b1,
  Z.shiftl b0 0 + Z.shiftl b1 8 = b0 + b1 * 256.
Proof.
  intros b0 b1.
  rewrite Z.shiftl_0_r, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 8) with 256. lia.
Qed.

Lemma zr_hold2_land255 : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.land (b0 + b1 * 256) (Z.shiftl 1 8 - 1) = b0.
Proof.
  intros b0 b1 H0 H1.
  change (Z.shiftl 1 8 - 1) with (Z.ones 8).
  rewrite Z.land_ones by lia.
  change (2 ^ 8) with 256.
  rewrite Z.mod_add by lia.
  apply Z.mod_small. lia.
Qed.

Lemma zr_hold2_shr8 : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.shiftr (b0 + b1 * 256) 8 = b1.
Proof.
  intros b0 b1 H0 H1.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 8) with 256.
  rewrite Z.div_add by lia.
  rewrite Z.div_small by lia. lia.
Qed.

Lemma zr_hold2_land15 : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.land (b0 + b1 * 256) (Z.shiftl 1 4 - 1) = b0 mod 16.
Proof.
  intros b0 b1 H0 H1.
  change (Z.shiftl 1 4 - 1) with (Z.ones 4).
  rewrite Z.land_ones by lia.
  change (2 ^ 4) with 16.
  replace (b0 + b1 * 256) with (b0 + (b1 * 16) * 16) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

(** [hold >> 4] decomposed: quotient/remainder form for the CINFO and
    FDICT reads. *)
Lemma zr_hold2_shr4 : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.shiftr (b0 + b1 * 256) 4 = b0 / 16 + b1 * 16.
Proof.
  intros b0 b1 H0 H1.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 4) with 16.
  replace (b0 + b1 * 256) with (b0 + (b1 * 16) * 16) by lia.
  rewrite Z.div_add by lia. lia.
Qed.

Lemma zr_hold2_cinfo : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.land (b0 / 16 + b1 * 16) (Z.shiftl 1 4 - 1) = b0 / 16.
Proof.
  intros b0 b1 H0 H1.
  change (Z.shiftl 1 4 - 1) with (Z.ones 4).
  rewrite Z.land_ones by lia.
  change (2 ^ 4) with 16.
  rewrite Z.mod_add by lia.
  apply Z.mod_small.
  split; [apply Z.div_le_lower_bound; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma zr_hold2_fdict : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.land (u8 b1) 32 = 0 ->
  Z.land (b0 / 16 + b1 * 16) 512 = 0.
Proof.
  intros b0 b1 H0 H1 HFD.
  assert (Hq : 0 <= b0 / 16 < 16)
    by (split; [apply Z.div_le_lower_bound; lia
               | apply Z.div_lt_upper_bound; lia]).
  unfold u8 in HFD.
  rewrite (Z.mod_small b1 256) in HFD by lia.
  change 32 with (2 ^ 5) in HFD.
  apply (zr_div_of_land_pow2 b1 5 ltac:(lia) ltac:(lia)) in HFD.
  change (2 ^ 5) with 32 in HFD.
  change 512 with (2 ^ 9).
  apply zr_land_pow2_of_div; [lia | lia |].
  change (2 ^ 9) with 512.
  replace (b0 / 16 + b1 * 16) with
    (b0 / 16 + (b1 mod 32) * 16 + (b1 / 32) * 512) by (rewrite (Z.div_mod b1 32) at 2 by lia; lia).
  rewrite Z.div_add by lia.
  rewrite (Z.div_small (b0 / 16 + b1 mod 32 * 16) 512)
    by (pose proof (Z.mod_pos_bound b1 32 ltac:(lia)); lia).
  rewrite Z.add_0_l. exact HFD.
Qed.

(** THE POSITIVE ENTRY. *)
Lemma zr_zl_entry_pos : forall z b0 b1 rest obuf put cap,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  ZlibHeaderOk b0 b1 ->
  Z.land (u8 b1) 32 = 0 ->
  exists z' dm,
    inf_step zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
    = InfCont (zrq (zr_zist_t M_TYPE dm) z' ([b0; b1] ++ rest) 2 obuf put cap).
Proof.
  ltac2:(KReplay.run1z (kr_t_Gap7WrappersD ()) [] "#,4'p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g001NS11Q11g001lS12Q11O1g002LQ!s>'3eS13g004@S14g004\S15f5O2g005:S16f5g005VS17g0064S18Q!s%7g006YS19O1O1S1:O1S1;O1S1<O1S1=O1!s>%>O1S1?O2O2S1@Q1@g007>f7f6!t>$8hS1A!te%9BS1Bg009`S1Cf7O1Q17Q1=O1S1DO2Q15O3Q13Q!sU$Q1BQ1Cf9!sK$g00;7S1EQ!s%&!t_&FO1S1GO1S1HO2!sr$!tl$I!sm&3Q14Q15g00;\S1J!su,Q!uA%KO2S1LO2!sM$L!s>$!sx$MO2O2!tW+g00<<S1Ng00<\S1Og00=9S1P!su+?O2Q1Cf8O1!tS&EQ!tc%QO1S1R!uO+!uL-8O1Q!ui+O2!vF$=VS1SQ10!s%$S!x9%Q1Ag00>0S1Tg00?QS1Ug00A1S1Vg00BBS1Wg00CQS1Xf=g00DeS1Y!u&%EBS1ZQ11f<Q!s-%;g00EbS1[!yF$O3O3f:O3S1\Q15f9f8f7O7!tW$FBS1]Q!t$$GcS1^g00I:S1_f0O2S1`f1Q1\!u^$8!wO+a!sg+1O3i202dmpB0120O2i212z'!s4$1O2f1!u~0;O1Q!x&%!wz2Q!wu%<O1Q!wm%b!wm&bQ!we2Q1NQ1OQ!wV%<!wV-;!wV%!wF8;!wF3!tJ6=!tJ+c!tJ&c!tJ@=!tJ-<!tJ><!tJ1Q!xc7Q1TQ1UQ1VQ1WQ1XfAQ!xE$!x8&@!s-&?Q!x;/>O3S1dQ15f=f<f;O7O2Q!x6$Q!wz%dQ1a!sA+1O3!wg'!wa+0!ux3?!ux+e!ux&e!ux@@!ux-?!ux>?!ux3!ss7A!ss-@!ss>@!ss/!vkHE!vk0D!s-&C!vk0BO3S1fQ15fAf@f?!vk4fQ1a!sA+!vk:!uI4C!uI-B!uI>C!uI/g00JXS1g!ss%fE!sh$S1h!uR'1Q1Bf0!|T,i221z!tU$2f9fEg00K4S1i!s_$g00KWS1j!ta'h!t]&NfDQ!#7g&k!tc&!xv%k!s1,RO2S1l!s4'!uM+NfG!ta&m!st+F!s8&nO2S1o!sa$O2pB1000!s+%Q1j!u@&!sv%fE!t6,!s`$p!s4'm!s_5!t>'q!sb&GO2Q!sW,NfI!sF&r!sa1S1sg00LHS1tfH!sI$g00LiS1u!vf'?!w7$S1vO1S1w!s<%fI!u_'?g00MBS1x!t/&O2Q1rO2O3!t,%g00M_S1y!sD&Q16!uD,z!|h-NfJ!s<&{O2S1|!sO${!sx&!sq+NFS1}!sP&!sH$!tj$2S1~!sq$!s7%NfK!sq%20!v]%20!sL$!sn/mS21!sM&Q1v!u`'xfL!s9&5!u6-OSS22!s@+!sS+NfM!t5&3fM!sU'Q1x!s=+4!sM&N!s6&5!s6$t!s6&Q!vi+O!vi+Q1xfO!sT&6!yJ%!s5'7!vq,Q1y!s=&Q!va2P!sS&8!v<%28!v^0Q1}!sH&Q!vN2Q!s^&9!vN&9!vN0Q21!sH&!vI0R!vI3Q22!s;+!vD-S!t'&:fS!vD/!s=';!sM&T!s6&<!vD%!v2%f7!s<$f!x7$RO2S2=Q!zW,R!zW%2>O1S2?!s<'!s^$!up%f1O2S2@!v~'RQ1xQ2@!}/&Q1N!s3,!th'S2AQ1y!s>'S2B!zo'!s4$C!w4/!t8&9!t8%2O2S2D!sN&E!wF&E!~B0S2FQ1}Q!sL+G!t&$!u;$2S2H!wX'R!t&,:!t&%3O2S2I!s\&J!wj&J!wj0S2KQ21Q!sL+LQ2>!wq+!st&;!st%4O2S2M!#6b+!sg'NQ22Q!s?&S2O!sg-!t]'<!sg%!t}$P!sg%2P!sg,Q!v}$!s?%S2R!sa0=!sa%6!x6+!#9~$!vl&f\O2S2TQ16f\!xu&U!sC,^O2S2VQ16f^!sC&WO2fVQ!s:%_!s:&X!sW,a!wE$fa!s@&Y!s@,bO2S2ZQ16fb!sC&[O2f[!sD&cO2S2\Q16fd!sD&]fNf5O1!#6F'f@!w7,^fNf2!sB/HO2S2_!sE'`!uW$[g00P9S2aO1Q12Q2aO1g00PeS2bQ11!z^%cg00QCS2d!#Kx&QaS2eg00RES2f!s;'S0S2gg00SOS2hQ2hg00SoS2ig00TOS2jQ!sQ&Q2gQ!sG$Q!sB$U3S2k!#Fy$U^S2l!td$9O2S2mg00VAS2ng00VhS2o!sA$!um$pO4g00WKS2qO7S2rg00WkS2sQ2hO1Q2e!t:7Q!tQ9Q!tL$Q!t+&!yQ$tg00XMS2uQ2mO4Q!t2%vQ!t,&g00Y4S2w!ss9vQ2rO7O8O8g00YX!sK,iO2S2xg00Z:f0f2g00ZlS2yg00[FS2zg00[fS2{O2Q1AQ!s6$\Ff0f2O2Q2{O3dg00]2!tr%f1O3O4S2|i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126S2}!su$6f0!vt$!y;&!x`$~!zP,2O2S30Q16f2!sM$!#=30pB1126S31f0fhf3f4O3i277__arith!tE$7i286__sat2!s6$8i29!s6%3!s6$9i2:3H17!td$:i2;3H16!s3$;f1f0O2n20010!s#$12!s/&i2<3H15!sM$<i2=3H14!s3$=!sZ?>2r1!tB$>i2?2q!s2%?i2@3H1!t[%@i2A3H1!tx%Ai2B3H1!sM%Bi2C3H10!s3$Ci2D2H9!s2$Di2E2r!s>%Ei2F2q!s2%Fi2G2H8!s2$Gi2H2H7!s2$Hi2I2H6!s2$Ii2J2H5!s2$Ji2K2H4!s2$Ki2L1r!s1$Li2M1q!s1$Mi2N2H!tw%Ni2O2H!tv%Oi2P2H!tu%Pi2Q2H!tP%Qi2R1H!s1$R!s+$!t[%9i2S!wG%!t;%SO3O6!#Ej+E!#O@-!#F=$n!#5b-Q1Jf0!#J~$32!yM%32!#J~%!#F>%6fFQ1ifFQ1?Q!#F4+n!y}&hO2S33!#8-%!sx$33O2Q!#Ez7!#Cw$S34!sb&m!#7F%!#E44F!{'/FO!#E1,34!sT5!s~%Q2_!sM$|!sE1t!#Ea&35!#A;+J!#A;/!#Ch$O2Q1{!#=2,36Q1y!#DV&37!#A4/20O2S38Q16Q20!|X0S39Q1}!#DB&3:!#A32!#C_$S3;!w3&;!#<G03<Q21!sK+=!#@i+24!#<,-3>Q22!#D%&3?!sM-5fN!sL,@Q1x!#D?&3!sF%7!xl$t!#CY'!v0'P!v00P!v0'28!#D80!#CX&!v&/9O!#?f$9!v#0Q1}!#CN'!uy1!#C<$S3B!uy&B!#D-3!#C^22;!#D#1S!sG3<fT!#Cu-!#Ce%3C!ud$NfU!s6&D!sS$=Q2AQ2BQ2FQ2GQ2KQ2LQ2NQ2OQ2QQ!#?1$!#>p1]!uY$f]!sm&E!s@,_O2S3FQ2XO2fWQ3FQ16f`!sM&GQ13Q2ZQ2[!s/$\Q16fc!sB&HO2f\!sj&dO2S3IQ16fe!sD&J!#>H%!#>5'2`Q2}Q31f0fi!#7@$!~L$7!~h/!#6r$!#6kB!#6d$!#6]B!sx$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#4X$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#56/!s+$!#5+%!#4c,F!#4c%K!y[&K!#Xc'!#5<$m!s+$!#E$0!#;a&!#3~&!yk&0122f3fGQ1ifG!#5<&o!#5%-1oO!#5%7r!sw%34O!#4w8qQ1sQ1j!#QD'!x\$IO2Q1pQ38!#4V2!#Pw&!}I'K!}I0!#3X$O2Q20!}I1!#Pf&!}I-!#3d$6Q3!#HS$!}I/!#Pg&!}I-23!tj%23!}?4M!|v23A!}?2N!}?37fO!sF,6!s9$8!#3y%P!uV2Q!uV0Q!uV+9!uV1Q!uV6B!uV&B!uV4R!uV6:!uV&:!uV4!#3N23C!uV2T!sG3DfU!#3o-!#3_$!#3l%V!s3+!#3iO2VQ2W!#3X+`O2S3LQ3GO2fXQ3LQ!#Jq$2\Q3HQ13Q3IQ2]O2f]!sV&eO2S3MQ16ff!tN$!#3A=j!#3A~!#3A~!#3Ad!~h1!#]T$Q1nO!#a5/!#3A<!#?&&N!#Us'!#3C-0!#3C-!~S&Q1OQ3N!~z$S3O!#AW/OO!#3T5!#>q'PQ1{O!#3V735Q36Q37Q39Q3:Q3<Q3=Q3>Q3?Q3@Q!#=w0!s{&!#Yb%3Q!u-,!#Wb1!#<|&Rf1O2S3S!}K'RQ1xQ3S!tV&Q1N!s3,!}T-!s;'Q!#WT7!#Yl%3T!#K?$U!#T<$3VO!}t%V!u[0Q1}Q!sI&Q!#WF7!#=k&Wf3O2S3X!st&Y!vw%3Y!~<3Q!sI&!#WC5!#>N&Zf!we$[!x@/!~Y&Q!s<'!#W@4!~F%S3\f5O2S3]!sN%3]!~w-Q!s<'!s^/W!s^&^!#W@'Q!#?K-WO2S3_Q16!sO+`!sC,XO2S3aQ16fX!sC&bO2fQ!sD&YO2S3cQ16fZ!sD&dQ13Q2TQ!#X%$!s/$!#Wm&2XfG!#3%%!~x+af6f7!~x0!~r%A!s+$B!~rBC!s+$D!~rB!~H~!~B7!#J4$!#hg$!xL'g00]QS3eg00^6S3fQ11fGO2S3gO1!vi%g00^VS3hQ3g!#m3$!#L`%!#=4%fIO2S3i!sx&!~,%i!~,8!#<W$fKO2S3j!zi&k!#>_2!}]$3PfJO2S3l!z-&!}V'3j!}B1!sl%O2Q3k!}:2j!}:>!#=Y$fLO2S3m!tV&nO2S3o!}:$n!}:5m!}:>!#>-$fMO2S3p!st&q!}7&q!}75p!}7;!#h7%3rfNO2S3s!}78s!}7;!#?0$fOO2S3t!tT&uQ3t!}70!s?'v!sa,3QfPO2S3w!sA&x!}60QO2Q16!#?V'!xK%hQ!y<%QO2O1O2fK!sS&S!sS%!#>^&!sj'!#51$!#>H'!sj1U!sj&PQ!~$%Y!sL&1Q1[Q!#`C-Q2cQ!#`/%!#^>;!#]Y'Q2vO8Q2xQ2|!{s$!}{%!#Ud$!#YJ$6!t1$!tn$0O2Q2~!zC+126f0!to,YO2O1fAO!#W0$!#Zc$H!s+$I!~`BJ!s+$K!~`B!~6Ni2T4cst!#Y,$T!}R+_6S3yfGO1O2S3zeQ3zg00`PS3{!#:p%3y!#yA%J!s-&I!#yI-S3|O1Q3yfH!sh%!#^s$AQ11f0!yr$aQ3yfIO1!|o%0122g00`n!#;x+3hg00aYS3~Q3~g00b8S40O1O1S4!s'$2!vl,HO2S43O1S44O2S45!t/&!s4%6!#ye'46Q46O3g00bW!t3$!t`&O1!te$i2U1x!tY$U!s>-!#e:$c<!u3&1f0O3O1i2V1y!sR$V!sX&45Q46g00cZ!t%'!s%/O!t0$!t''!s19O!sS&2y!tB%d@!tM+dcQ1O!xa%O4O2i2W1!$,H$Wi2X1n!s1$XQ42Q1ag00eGg00elS47!tP,3hQ3h!tH:47!tB%Q3hf0O1O2!s>'1Q1a!sA&1aO2O<Q44Q44!s9&44O2OB!vt%!s9'6!sL$3eQ43!#86&!sN$Q1jQ!#6u&!}b&l!#7s$3o!#7O2!#6c'!#7E'm!#7E0m!#7E'n!#7E1m!#7E4!#63$6Q3q!#6~4p!#6~7!#5d%S48!t{%48!#6m4!#6/23v!#6Q2t!sH3xQ3w!#65/!#5r$!v{$!#62$RfQO2S49!tM&:!sA$!#5F&!sQ$6!#N4'!#E-'a!{m,R!#5L$S4;Q4;O3fL!sa&T!sa%!#Bi%4<Q13Q3_Q3`!sm9V!sm'=Q4=O3fQQ3cQ3d!sP$!#6<=!#m==g00fKS4>Q!#mH+aO2S4?Q2mO3S4@g00fnS4AQ4@!#mP%!#6eE!u2,f0O2S4BQ4B!w#$!#6j1Z!uF$1!#6h~!#6hH!#6`$O4!#5:-!tr%Q3|O2O!|a%Q46O3e!yL'}!#6'+!#6H$4CO3eQ3y!$1L%3|fHO3O1S4Dg00gU!s7%2!#C''4DQ4CO3Q2yg00hiS4Eg00jGS4F!$2=%L!$2=/K!#7z+!$2=,IO3Q15fHfGfFO7O1S4G!zB%!st$keS4HQ4G!#O>$4EQ4HQ4E!$3b;4EQ1Tf2g00mCS4I!$3o+P!tX0O!s-&N!tX0MO3S4JQ15fLfKfJO7S4KO2g00ncQ4KO1g010D!s0'1d!s0'3B!s0'4!sN+6!sN+7!sN+9G!s0':gQ1VQ!t'%1<I!s3-=i!s3-?IS4L!s6-@k!s3-BM!st'Cn!s0'EN!sG-Fo!s3-HR!s3-J6!sW'KV!s0'M5!s0'NW!s0'P7!s0'QZ!s0'S;!s0'T!s:+V!s:+W]!s0'Y=!s0'Z\!s0'\!sN%n0112U000P0!s#b!$8U-4JQ1a!x#'O1S4MO!$8X3!#:t$!#;J&1][S4Ng01_9S4Og01`VS4P!yF&M!yF0L!{$,!yF-J!zx%IfHfGO7S4Q!$HS%4R!#6C+!$EY$!$B|'4SO1S4TQ4R!#WO'4T!sO$!{7:2zQ1Tg01b2S4Uf2Q15O2S4VQ!y/$g01bOS4W!u&&Q!u&0P!{R,!u&-NO3S4XQ15fMfLfKO7S4Yg01clS4ZO2!y5$eJS4[!tD%ffS4!$E6$<O1S4]g01hDS4^Q4YO1O2!tl+i`S4_g01j>S4`Q4UQ1Bf3Q1aO!u#%O1Q4Ug01j\S4af0O!v6+!s%/!$LX'!s5+E!$Jb$4b!vv%!s$5S4cO2S4dO2Q1]Q4Wg01l;S4eg01mZS4f!v6&R!v60Q!v>,!v6-OO3S4gQ15fNfMfLO7S4hg01o9S4iQ4iQ2zg020ZS4j!uA$22:S4kg023YS4lQ4PQ4hO1S4mO1O!$$A%4ng0256S4oQ4m!#wf$4mn!#86&20000g026WS4pQ15Q2{Q15!ta+4S4qO2S4rQ4pg0287S4sQ4OQ4rO1O1g029VS4t!sX$!#DA$BQ!vx7Q!vH,uO2!sR,1J!sU+IO2S4vQ!sF%!#H1,4wO4!y#%2:6S4x!#CC$g02;YS4y!xB$!xl&2=7S4z!xd,7!{S%!xi%Q!x~&NQ1Og02=TS4{g02>4S4|Q1I!#]f$IO2Q4vO!#U8+2O1S4}!xE$g02?VS4~Q4eQ4hf0O2S50g02A2S51!tU,!t6&4|Q1Kf0!tw$B^S52!sq$53!y6$~Q!s`$D=S54!s`/zg02EkS55Q1HQ1O!sk%g02FHS56!sv&S57!tx&S58O2S59Q55Q4kQ4lQ2zQ4jQ4nQ!xY%58!xY6S5:!y1$58!#_n$!t]$4eQ4fQ4hQ5:O2Q57!u,$GkS5;!tm$1]!sH$Wg02IVS5<!sS%g02K4S5=g02LUS5>Q5:Q4{!w='!t/$S5?!vf'2g02N5!yw'!xN'S5@!}t%4E!w~%Q4aQ5!$U[&8Q1>!yK$5A!x4'1_g02OWS5B!uM3CO2Q4x!sc$S5DO2O1!sH-10!s4/0!s4>101g02Q5S5EQ50O1i2Y1b!#8x'21112Y1012Y!sh1!#8P/XQ1a!#5,&!$J#6!s-$2Q2yg02RVS5FQ4^!#3%%N!#3%/M!#8E+!#3%,KO3S5GQ15fJfIfHO7S5HO1S5I!#8<$5Fg02T2S5Jg02UNS5KQ5G!}b$VhS5LQ3y!s6$!vn&!wY$15O5Q5!$'[%5FQ5JQ5K!tX0N!t`,!tX-LO3S5MO1S5NQ!t$&M!#3}&5O!t'-S5PQ5F!#Ad<[!s+$\Q4]!$4C$!{v%_!}k'BQ4T!#Gt$5Q!}M'5RQ4dO2S5S!#6r$!{'&!ve%S!u30R!#6p+!u3-PO3S5TQ15fOfNfMO7S5UQ!#6c&!|W$U!|f&4PQ5UO1S5V!#6T+5WQ4oQ5V!#6O$5V!zM1Q4qO2S5XQ4pQ!#6/$5X!{0%YQ!#6,$!#5,&Q!#5$&Q!#4{-Q!#4v&!uo$!#4w&S5Z!tK&[Q4}O2S5\!}w,5U!~}%]Q!#4=/!#3y+]Q!#3t1Q!#3B4!uL+58!uL6S5^!#3B:5UQ5^!#3B%Q!#3=1Q!#38$5UQ5=Q5>Q5^Q!~v-Q!~a$!}u$!}maS5_Q5EQ5]O1S5`!}i7!}[0gQ1a!#<R&O1S5a!}^:YQ3{Q4[g02WE!|#$!{Q$5O!#?<%!{L%!zY$bQ1OQ4{Q5KQ5M!wo&c!#9s%!s<+!sV%!x@,d!#7t%O2Q4]O5O1!{s$!|6?f2Q5_Q!uX:!u=<X!#Wc%5c!#3+$!~2$5c!#D+&fO!#D'CQ4_Q5R!{|$a!#3$%5TO1S5e!v/$!~]%T!#3_'!v1$fQ!v4'!#Da%!v$'TQ!up3S5gO1S5hQ4c!yt+W!yt,4iQ!|]%!|P+!#?''5hQ!#?<35h!#;j%i!#?83!}-+Q5g!}/85[!#>k-Q4{Q4|Q1IQ5g!u$&Q5iO!#>b/!{s/5U!sO$S5jQ!#>V:!sp%!#>R$!}T'j!}T5!#>E/Q56!s`'S5k!tW&S5lO2!}z=l!}z3100S5!#DI$5l!}z8mO2Q!t,$!}zCm!#>&/!ss&!~/-!#=j2kO1Q!#=]-Q!#=X2!wY&kO1!~c@!s4B!~A/5TQ1a!#8'&O1S5n!#<y=!|&$KQ4J!zW$S5o!|5/o!|5a!#:&-S!#:2+!#:&,QO3S5pO1S5q!|[-p!|[1r!|[,S!|['f!|R2sO1S5t!|R7!#;_$TQ5pQ15fPfOfNO7S5u!#;9<uO1S5v!#;9,w!yo$v!#;9%v!#;97x!#;9,x!#;9$y!}g4t!}g6t!{8&z!}g?s!}gQs!}g+z!}g>u!sO$S5{!}g>s!}g4{!}gJ!t%$|!}g+}!}g6!vv'!sC%v!}g3~!}g%}!}g5uQ5~O2Q!t,$!}g:u!}g'~!}g0}!}gD|!}gJ|!}gnpQ1a!zY'O1S60!}g<!#qW&fPQ3rO2!}LMf2!#9W7!{m$!z{%!zn4f2!zm4!},&S61!zl?JQ5qQ!}m$f!}V&62!{#P62!{#'61!{#@62O2S63!{#=!sp$!{#063!{#I!t%%4!{#'65!{#>!sC%!{#366!{#$65!{#766O2Q!t,$!{#B66!{#/!ss'!{#=64!{#I64!{#b!zd>!#9M%QO!#_m'5Q5Q!$8%+5!zvH4`Q4VO1!uQ$OfTQ3TO2S67!#83<U!#9h/T!#9p+!#9h,RO3S68Q15fQfPfOO7S69!#8Y;69O1S6:!#8Y+6;Q4oQ6:!#8Y$6:!#8Y66<!#8Y+6<!sb$!#8V167!#8V467!y~&=!|hBKQ68O1!#;t+!s4$!#;t'Q5b!t,$!}'$>!}'Q>!}'+=!}'&S6!$py$O1S6@!{&/69!sU$S6A!}1&S6B!}47>!}44A!}4J!t+$C!}4+D!}45!wR+!sC$!wR0!}4$E!}4%D!}4469Q6EO2Q!t,$!}4969!}4'E!}40D!}4DC!}4JC!}4ES6F!#98J68Q1a!{8'O1S6G!}RCZO!#jA-9O!s9$!}W+!s9&!}\EzQ4V!#?k9!#D13U!}O,!}G-SO3S6H!{80H!{831OfUQ3WO2S6I!{B&J!zk'1JQ6I!#D;&!zs%K!#8{5!#3$$VQ6HQ15fRfQfPO7S6LQ6JO2S6M!#99=J!{'4M!{'J!t%$N!{'+O!{'5!#3t/LO1S6P!#3t'!{E$PQ!s]$6P!{E3Q!{E%O!{E5LQ6QO2Q!tG$!{E:L!{E'Q!{E0O!{EDN!{EJN!#9SR!{40HQ1a!wj'!#b#<g02XaS6R!z87eQ!#T2&fRQ3QO2S6S!#Vg$!yM-S!yM1T!uK$g02YCS6!$2D%Q!s<%3Q4U!s1&2O2!{T:!#A&%Q1OfSQ3!sy$V!zl&W!tE/V!x}&XO!#@i,S6YQ2zQ!tF,!%&_$!}6C`f3!zU+!{L+Y!},0X!s-&W!},0VO3S6ZQ15fUfTfSO7S6[!#9V&Z!}D0Z!}D6XQ3^O2S6\!uV&]O2S6^!#8Z'_!|U7!sJ$`!|X2^!|XJ!sc$a!|X+b!|XB[O1S6c!|X1cQ!s]$6c!|X3d!|X%b!|X5[Q6dO2Q!tG$!|X:[!|X'd!|X0b!|XDa!|XJa!#8wFe!|[>ZQ1a!xS'O1S6f!|^5!%?0'!#69$3S6gQ6R!wH'!#7o3V!#7w+!yh-TO3S6h!yQ0h!yQ6VQ3ZO2S6i!yQ&jO2S6k!y,$!{d-!s7$!}+%!sB%!}+%!t`;W!th,!t`-UO3S6l!t`0l!#CP'm!tc/WQ3\O2S6n!tc&o!#8A%!}I1!z{$!}IY]!t}0\!s-&[!t}0ZO3S6pQ15fYfXfWO7S6q!}I'p!u<0p!vv6\Q1Pf[!$7l$6rO2S6s!uC&tO2!|t&S6u!|wCtO2S6v!|w+w!|wBqO1S6!#X>$6y!|z,xQ!s`$6x!|z3z!|z%w!|z5qQ6zO2Q!tJ$!|z:q!|z'z!|z0w!|zDv!|zJv!|z7S6{!|l>pQ1a!wv'O1S6|!|l>!z|;Y!#7P+!x}-WO3S6}!xf0}!xf6YQ1P!$W3&6~O2S70!xf%71!{'%3S7!#C|&!w~+!zS%[!tT0Z!t\,!tT-XO3S73Q15fWfVfUO7O1!x\$74O!#Do'HQ74!#Dj+HQ!#DeF!#[{8!v94^!s-&]!tc0\O3S75!v9/!s4$!v93^Q1P!$s3&76O2S7!#M0%78O2S79!{L'7:!{L6VQ4o!vI,_Q75Q15f[fZfYO7S7;O1S7<Q!sa$7<!{M27=!{M$7:!{M47;Q7=O2Q!tK$!{M97;!{M&7=!{M/!ss'!{M=79!{MI79!{M7!{</75Q1a!ub'O1S7>!#]#CQ1xf[Q4]O2S7?Q1PfZ!s3$O2S7@!y#XJg02YfS7AQ78O1S7Bg02[CS7C!s6&Dg02\bS7E!s6&Ff2Q5LQ4]!$t@$7GO5S7H!xQ+I!xQ/7<!{&%JQ7I!wi8<O2S7KQ!sf$!wlC<!wl0I!wl?f2!wfHH!wf8!wKD7?!w/P!#`Z&7L!v9%7JQ7L!v+17!}I$7BQ7DQ7F!xT&^!xT&M!|l%!xT'NQ!w9%O!vQTL!{?@7N!vRHO!vRY1xf[g02^AS7PQ1a!yR&QO2S7R!vZ'!sL$\!u_$f!#^2&!#6P&7RO2Q1Jf[!s`&Sg02^^!s5$!$c:%6rfZO2S7T!#Ib%4Q15Q7TO!$c3376f\O!$z_8j!#ZG0tO!#Jl,s!#L3%S7U!t00U!t05!sh+78!sh-77!sh+!$lx$S7WO2S7X!$T%2!#U4@]!#@j+!#7P,[O3S7Y!#7P/Y!#7P5]Q1P!%CL&7!vM$[!#7P%\!tx/[!tx+!$lE%!$U\'7VQ!$U\-!u@&O2Q7W!$U\0!s@&!$e{5!uR>_!#:++!uR-]O3S7^!uR0^O1S7_!uU4_Q1P!%E^&7`O2S7a!#QC27a!uR+b!wL&cO2Q16Q7c!y&0Q1}Q!sI&!$gB5!u;>`!uC,!u;-^O3S7d!u;0d!wg6`Q1P!%G\&7eO2S7f!wg&g!u;/f!u;+h!u;&i!zP%7i!~?&!$Xu+!sI&!$hd2!u8>a!u@,!u8-_O3S7j!u80j!u86aQ1P!%21&7kO2S7l!u8&m!u8/l!u8+!$kY$S7oQ!$Z[0!s?&!$j-2!u->b!u6,!u--`O3S7pO1S7!#{B,!s7%r!u44bQ1P!%Kb&7sO2S7t!u4&u!u4/t!u4+v!u4&wQ7v!{f,xQ!s?&!u-Hc!u6,!u--aO3S7xO1S7y!u--!s7$z!u-4cQ1P!%MM&7{O2S7|!u-&}!u-/|!u-&!u'&~!tR$!$|'&!%Mn$fcO2S80!~V2!sH%!%6n$fdO2S81!~g081!~g'1N!s3'S8!$|'1!s>&!$qo8!%'T%eO2S8!%AW$S84O!}P$84!}P4!sI&!$ql8g!u~%85ffO2S86!st&7!|1%87!|14!sI&!$qo5!%bL$S88fgO2S8!$aL%8:!zj2!s?&!$qr5i!sg&;fhO2S8<!sg&=Q8<!yE/!s?&!sa0j!sa&>f!$2,+!$bj,jO2S8?Q16!sO+@!vr'KO2S8Afd!sP&lO2S8BQ16f!%cu$S8!wG,fo!w&$fo!s@$Q8Afi!s?&!$f1$f!%7[%!$bS1g02_GS8D!zm$!$b]GQ2tQ2u!$bX&KO2!$bBAQ8Af!$`k$7S8EpB!$}4~!$}4{7?Q7SO3!#@S%6yO!#O2,6y!#O2[1xf`!#DL$8F!~0$S8GO2Q55f2Q8GO!#H82!#Mq$aQ7dQ15f]f\f[O7S8HQ4PQ8HO1S8IO2Q5JQ7AQ7gO1Q7C!s-&E!s-%1OQ8F!#:8$!#E]%8J!#E]$8K!#E];8H!#E]%8I!#E]-8GO2S8LO!#E`/S8M!#Ec/8JQ5AO2S8N!#EfA8KO1S8O!#M}AdQ1a!un'!#i^?_eS8PQ2!w11!#HJ$S8Q!#8C&8RQ4t!wi'3Q1A!sX%!z0%Q4tO3Q14f1f!sR$S!~C'4f0f1!xo%!sU%2!s5$4!$}]'S8TQ8S!sF,3f2!sF0g02`A!t3%f0!{?00!{?'!$ua+S8U!tp&8TpB1!s>$1!s>$Vf0!uR&7M!yS&W!#Fy%7`f!u`$!%2g%!#3T$8XO!#Gj4kf_O2S8Y!#4}%Z!#Gp0g02`aS8[!yF&Q3F!sd&!vg%!%I?%Q1xfa!s9&]!#HY4!#@F&!#H6%h!tT/7w!sV3t!sq&!%hP+4]Q15O3S8^O1S8_!s<%fb!#:U%4]Q1xfb!tM&`O2Q1N!s5&!%B-0!s:%Q!%h8$!sT%a!#:]-fc!s<&b!sL%8!sk'!#:K'!sH&Q16!tb&2S8c!#:U%4]Q1Nfd!si&d!ue%8d!#:@2!sH&Q8^!#M@+e!s|&!%B_/e!sN3Nff!s9$ff!#9e,!s:&S8e!sJ&g!s6&f!s6$!#KIBh!s-&g!#@>/fO3S8g!#DN-!s4$!#@82hQ8!ux$hQ!#Hh18h!#@'-!#?a/!tZ>i!tb,!tZ-gO3S8iO1S8j!t]-!s7$k!t`,S8l!tc&iQ88O2S8m!tc4m!~S+n!#A#0!%2h&Q1N!s3,!#@|/!#F>&!#LpNj!uM,!uE-hO3S8o!vy0o!vy6jQ8;O2S8p!u<4p!u<+!$|o$S8r!zl&r!u0&!zl+Q!sI&!#LcPk!u6,!u--iO3S8s!u-0sO1S8t!u14kQ8>O2S8u!u14u!u1+!#H9%8wO!|4%w!#CN4v!#Be2!#LYBl!u6,!u--jO3S8x!u-0x!w66lQ1PfkQ1!&#l$8y!u24y!u2+z!#4z%!#Dd0z!t}3!w,Cm!u,,!t}-kO3S8{!t}0{!t}6mQ1Pfl!t}+|!t}4!#J<&S8}!tg%8}!#Ez/!s<%S8~!tzHn!u&,!tz-lO3S90O1S9!t}-!s7%2!u$4nQ1P!#F2%O2S93!u$393!u$'9!#JA$S95!#4p+1P!#FT%f!%K~'!#L>1p!sE%oO2S96!~=096!~=-!s3+!~=/!s;&!#L;8q!t#%pO2S97!th&!%~6%98!}$4!sI&!#L;8!#HN$fqO2S9!#KE%9!%TP%9!%TP3Q99!{h81Pfs!sn%rO2S9;!zL7!s<'!#L24t!sa%sO2S9!#Kn%9!#L+/!s<&S9=!s^0u!s^%tO2S9>!sH&!#dj$!#KC&u!v2$!sO&!s:$Of@!xM&HO2S9@fo!sQ&!~T$6fx!sQ&!sh'z!s=%z!sh/D!sh/Aft!sQ&|!sQ%}!td%Nf1O1Q8\Q!%xd'9Bp-0p-0!tp$!s%5ZQ2ag02aRS9Cg02b>S9DQ11g02bgS9EQ11Q3~Q3~Q41O1O1O2Q!sF$Q!sA%41O2S9F!s4'0O2S9GO3O3g02cPS9HO!#Mz'O3!#M|,d<S9I!sm$!s+$!#N0%f2Q!%zB$5O2O4f!sD'!s+/!sF%7O2f7!s\'O4f4!s2-3!sz27!sZ&6O2O4O4O4!%B3C!s=8g02dZS9J!%y~[!y>$KQ4AQ2t!#P3%O6!%CE+!sh?4>!wX%e>S9L!sy$!%|B$!%#>%2S9MQ2pO3!s>'E!s>+NO3Q4A!sg%Q!sb%9K!sM&4bO2!sZ,8!&H\+O2S9OO3!ts'8Q!%|tB!%}3VtQ2n!v9&4]O2S9P!#S@'!t<'w!s}Yu!uI'GO2S9Q!s}&g02eaS9R!sc7f9O6!u_^!y'W9P!xxX9M!x=4PQ2mO3Q9Q!wxO!vb@m!ti$!y:%SO2S9S!wa4!s}V9O!uh0!srD!xl9!x/::O6!tLBS!#ZE,M!#ZE'!uJb!z,%9N!uJ4!~+DQ2m!t\'IO2S9TO3!to-H!to,8!s$/!%?`@i2Z4__x!#UN$Zi2[4__x!#Ul$[i2\4__x!&&0$\i2]4__x!s^%]i2^4__x!&'$$^i2_4__x!%?t$_i2`4__p!&,7$`i2a4__p!t0%aS9U!#9Q>2>g02fES9V!#<A&!#@2,!&,P$f3O2!#@/'f7!&7O$!#<q'!#QH,!sB$9!#>Q'8^Q!s|1f4!sm&4]f3O2f!%zO/!sG$3f!%N''f8Q!$@k$3f=Q14f8!%s<'!t9$8!#<`'7!#<`+!sr%!s+J126!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$aS9Wf0!#BN&Jp+01A!#cw$9X!#=v$H!#5}%Yf;fHf:Q9Xp+01@!sP$fIf@fMfNfTfgfif7O!%k3$!%`Q-!%lE~!%lE~!%lEC!s@%!%F7$2zQ4tQ8!%;c%!s4%2z!#b`Cf2f!#b:8bQ7jQ15f^f]f\O7S9ZQ4PQ9ZO1S9[!#b:+m!#b:%m!#b:%m!#b:%]Q1P!#cX%O2S9\!#b:$9]!#b:'S9^!#b=29Z!#b=%9[!#b=-!su&!#J4%_O!#bE09`!#bE/9\!$%&F9]O1S9a!tV%b!#bE=jQ1a!uy'O1S9c!#bH9YQ!#bC-8WO2S9d!wW$UQ!#`,,1x!#^~%S9e!|n&!#`4$ef^O2S9f!#I<%!{q$9fO!#`44sf`O2S9g!#B2%hO2S9i!}9/Q8[!w>&Q3LQ!#`#'8`!#_u5n!t=/7n!t=/7~!#_u4!#^v%!#__'cQ!#__-!#^s%9jO2Q8b!#_X0!#^m%!#_M-!#^X$6Q8!#^F$!#_C-!#^X&!#_80!#^F$S9!&Tz%9k!#_83!#^h28e!#_11f!sG3ffg!#_&-!#^r%9!#Ay$Nfh!sV%11Q1t!#[C+!#Q#&8q!#Pn/!#Y[%O2Q8r!#[}1!#Yu&!#Pf,!#XA$6Q8w!#PJ3!#XA'!#PJ0!#VY%S9m!uw&m!#X{4!#V|28~!#WF2}!sH295Q94!#O_/!#S}$!ux%Q!#Uf@o!#Un+!#Uf,mO3S9nO1S9o!#Uf,!s7$p!#Uf3oQ1Pfn!#Uf'q!#Uf3q!~X&!td,t!#TW+!wQ'97!wQ0!#T+%O2Q9!&6|0!#TF+!wQ-!#T&$6Q9:!wQ4!#T&'!wQ1!#S^%S9r!wQ&r!#Td4!#T%29=!#TK2<!sH3?Q9>!wQ0>!wQ21Pfv!#>z$uO!#y55v!u>$!sI&Q9@f!&LX&x!s?%y!#So1{!s=%!&ZT$Q9Afu!s?&}!s?%~!#S]-9BQ9UQ!#=@3B!#=@%sO2Q!#=6+sp+01A!sF$!#=6'Ufhfj!#=6~!#=6~!#=6j9dO3Q8P!w}$BQ1OQ9eQ1P!$=o%O!$@2$S9tQ15g02fbf_f^fYfXfVO5!%]6+5Q9t!$r0I!#<P1!#=q$dQ7xQ15f`f_f^O7S9!$uG&4PQ9uO1S9v!#<n19j!}<&O!$>l7V!$}C=!#>e$}!#>e%}!#>e%}!s~,P!#qZ'Q7GO5!$?3$!#<s/xQ1a!t{'!#x:?h@S9w!v#NcQ7pQ15!w+$]O7S9x!v#-xO1S9y!#?o2`!#?o'z!v&1S9{Q1_!uk0u!uk&u!uk&u!sj,P!#u2%!uk+S9|!un4pQ1a!tj'O1S9}!uq3g02hZS9~fa!tQ%:0Q9w!um99`!tl%9aO2S:1!t8-Q9~fb!sf&2!#A$2!t@'g02j<S:3Q11Q4jQ:3Q4ig02kZS:4g02m:S:5Q4HQ15Q4T!zR$5Q8L!s/&15O9g02nXQ1H!s9+Q4tg0306S:6O6S:7g031P!sD+g032nS:!#['$Q15O5S:9g033Lg034jS::Q15O1Q!s-'!s^-6J!ww'O7S:;g037d!tD,15Q:6Q!tB%<!tk&7!ut$f6i2b1ii2c5s_hdri2d5s_wini2e5s_curi2f5s_tabi2g5s_bldi2h6s_holdi2i6s_bitsn0112b00017012c12d12e12f12g12h12if3i2j6h_modei2k6h_lasti2l6h_wrapi2m:h_havedicti2n7h_flagsi2o6h_dmaxi2p7h_checki2q7h_totali2r6h_head!tR,9012j12k12l12m12n12o12p12q12rS:=!%``&39BS:>O2S:!#<B&:>Q:>O3S:@!sJ%!$GI$A!s0$f\!$/$'7r!s='Q7rQ7r!%iJ%3:[S:Ag03<7S:Bf`f_Q5Lf^f_O2O3S:C!s[%:AQ:CQ:!%j#$!%O,8d!s-&c!#?J/bO3S:DO1S:E!#?G%!s4%F!#?B$1a!xI&5S:!%j1%!t'%!sU%5LQ:F!#?q1!sU%Q:G!uP&0Q9~ff!{~&H!uZ&0Q:HQ:H!sI%4jQ:4Q:5Q1_Q!{^/!|41!sJ&!|&2!#3\1e!#@s'!|?+Q:7Q:9Q:;Q!zf2S:If6!y{DS:Jf3!xuLKQ5@!tG?S:L!ux%!uj/!u^%:Jf7!t6J!sX,6!sXT5!sXT4!sXLK!s[,2!t5T1!sXT0!sXJO9Q4jg03=SS:MQ:I!uz/!xd:!sW%?1S:NQ:I!uy/!sW@@OS:OQ:I!yH/!sW@AmS:PQ:I!vN/!sW=!un$I!vH/!sRD0!sRDO7Q:L!#]l$!zS5!}3O9l!}3PQ!}3HR!{{TR!{{TR!{{TR!{{N!sX'!#3KLS!s[,!|USR!|UTR!|UQQ:MQ:Q!|PIQ:NQ:Q!|KIQ:OQ:Q!|FIQ:PQ:Q!|ANQ!|ANQ!|AJ!#:O7S!#8MA!#gc%0Q9~fi!{n&TQ:T!s>%!#<H$8jQ!$6:%!#<8%!s:%5LQ8k!#='2!s^%:AQ:BfgffQ5Lfeff!#>X$UQ:U!#h{&Q8tQ8t!#i1'gfgO3Q:@g03CKS:Vg03CiS:Wg03EHS:X!~d_1xfn!#[4%!~kNY!~kHZ!~kTZ!~kTZ!~kTZ!~kTZ!~kN[!s[,!~kSZ!~kTZ!~kVY!~kNY!~kNY!~kNY!~kNY!~kNY!~kHS:\Q9~fo!{2&]Q5JQ91g03FgS:^Q:^Q!$6~-g03GFS:_!{h$aO2S:`!~,'S:aQ:BfkfjQ:^fifj!~$%bQ92fiQ:>O7Q!}S/!#4%/[!#EPCcQ!ti'!ta'!#IX2dQ!t:/S:eQ:eg03GeS:f!v-$Wi2s5q_retpB112sQ:W!s>%!s5%f0Q:>O1i2t1fpB012t!t~$\Q:]Q:a!t''O6S:g!s?$!t`$!tD,O6S:hQ:V!sy/Q:gQ:h!s%$!tQ$!sA-i2u5q_ou!tZ%uS:i!s_1if0fjO1!tW;O5S:j!tU5O5S:kQ:VQ:iQ:jQ:k!s%$!uu%ii2v4q_in!t1$vS:l!sL$lf0Q9p!t8:O4S:m!t52O4S:n!t2$lQ:mQ:n!s%$fQ:AQ:li2w4q_ob!t2$wS:o!sL$of0Q:BflfkQ:^fjfkO2O3!tA7O3S:p!t>/O3S:q!t;$oQ!s@0aO3Q:qQ:fQ5FQ:oi2x4q_br!tF$xS:r!sW$rf0!yJ$oQ!{0&!#hH-!zx,!tX4O2S:s!t;+O2S:t!tR$rQ:sQ:t!s%$fQ10Q:ri2y3q_z!tF$yS:u!sK$uf0Q9~fp!|b$!t+1O1S:v!t%%O1S:w!s~$uQ:v!s%$wQ:f!~u$ui2z4q_s!y5%zS:x!sL$xf0!#:}ao!#:}Ty!#:}Gz!#:}Sz!#:}Sz!#:}Sz!#:}Sz!#:}K!sX,!#:zRz!#:zSz!#:zUy!#:zMy!#:zMy!#:zMy!#:zMy!#:zMy!#:zG!}10XQ2yQ:xQ:XO2O6!|w+!~S'cf6O!s$$!~9+!}E$]Q:]!#[P%:]O2!sI,5FQ:o!~h$aQ:df4!s@,:AQ:lQ:qQ:bQ:b!tD$AQ:b!sc/11Q:iQ:nQ92Q9!%$Y&92!sI2!#8_/kfifi!#_j%i!sr3WQ:h!#`9$Q:?O6O!$47$!&LQ%!s+$N!s+$O!s+$P!s+$Q!s+$Rf0!&MS%!s0`Q1AQ:!%`[$WQ8M!#h4$8OO2Q1WQ1^Q1_Q:=O2Q:0!$eK13S:{eQ:{!sg&:1!sW-!#56E9_!#4rF!#4oE!~TLO2Q!#j?33Q:V!#mu5!#m_'9yg03HBS:|!#74':_g03HdS:}!$bJ&:~!#pl8!#me05JQ7q!#:m%!$zE/:`Q:_fbg03ICS;0!$zJ%O!%l-%;1!#nD$!s-%E!s-%:_Q:~Q!sR$!#nD%:^!%6~';2!#q<$S;3O1S;4Q;4!#mC&!wdMz!wd~!wd;9~fc!vX%!#pI/S;5O1!}U$WQ1!$ip$MQ1T!s5/f0!x,1!#ug&9vQ!x$0Q:!$f9&S;6!w{Ky!w{'z!w{4cQ;0!$}:%!wv+7!wv&7!wv&7!tH%;6!sR%!wv&!wk'!#5?'1]Q1]Q2y!u\1]!#5H&!s<$Q1]Q;3Q;5f0!#31'!~%-O4O4!#y@D9{!#xE%2{!#xE9!#ty%!#t^4O2eQ8Nf0O6!#3B&!t;:9bQ!$6%6e!$ugD4tQ4tO2Q9^Q!$7?3!sy8!tX&9d!te-!%H;1^Q7YQ15fZfYfXO7S;8O1S;!&Pd$;:!s^,i2{4HCs!'Hv${Q1BQ7@Q5L!#Bi/KO2!#tM'2S;;O2g03Ibf[fZfUfTO4O6!$xDN!%{?$!#ye$\O1S;<Q7C!s1&=Q7E!s1&>Q1OQ8QQ1P!%;T%O2S;?!$<B$;@O1Q;;!#DI%S;AO2Q55Q;:Q;A!{D%!$=r,;8Q;9O2S;BQ;@!$<z+;C!#5X2;8!|Q&;9!uv/!sy'!$#&4UQ1BQ;?!$<l@S;D!|l%;@O1S;E!$x3AYQ1a!w|'O1S;F!yiX!%F]1!un$!vI%G!vI,!$|Q$!u~MG!u~4!uQ$!uI8!u-:JQ1Of[Q1P!'$A&;HO2S;I!y{$g03K@!ylZ4!%RK&;<Q;=Q;>Q1JQ4a!yb$!{$%5Lg03L]!s8,O5S;!%lF&S;K!v6,K!yY1;BQ!sN$!$~^8!vK;K!yK@4aQ;J!%MVH;J!%EB7!y/i!%Rg$7\O2S;L!v&+MO2S;N!v,'M!v,5L!v,T!sy$O!v0BL!v0CS;P!v3&LO1S;Q!v6m!ue%!%TA/tQ4oQ;9!u2$Q;9!t600S;RO1!uO&!#3v5RO2!vDIRQ!v44!uZ$!uRN!#8H1\!$#q/[!s-&Z!$#q/YO3S;SQ15fXfWfV!%Y]&!#;+E6{Q!%\c6!w$D`Q2{O1Q6uQ!%]v3!sv8i2|2E!%4r$|!&\h$uQ72O1g03N<S;T!t>E4t!t>Nf0!%N`&N!%VI%S;U!s{'1f0Q5!&~Y'!$9z&BfZ!'Xu%!sL&Q1N!%W:%!%Nv+S;V!t#/7QO2Q;V!#MY%;UO2!sn$g03N[Q1KO1O2g03O9fZ!%O8+;HfYO2S;W!$A3%4Q15Q;WO!$M>4Zf[O!%O8F!$-/$;S!$vi-!s4$15O2S;X!$,7';I!$Eq2;!%{B&S;Y!t^0Y!t^2!%MI%S;!%/z1Q1tQ!%PI&!%Me+]Q!$FI-!sb+[O2Q;Z!%Mh1]!$FL-7XQ16Q7W!$FD3!%N7'!$FD,!%LQ$4Q7!&OU$O!$F9,!%LQ'!$sw,!%10'!%H^0!%Jf3N!$Pc'7n!sP+7o!uO$!$:8$!$wn&!'Tu$fbO2S;\!uz280!uz0!%EQ%S;]O!%&z$!s6'^!$M~10!v,/!$M~%2O!$M~$2!v54!%ER'!v5-!%E6$4Q84!v54!%E6'!v5-!%DT&!$M{1!%Dj3N!%D='89!sP+8:!ub$!$v_$!$Hb&i!t}$!%DR%Q8Afc!s?&k!s?%l!$I:1n!s=%n!sV+h!s?&p!s?%!$zU$Q!%Ae~!%AezIfD!%Al';UQ52O3e!$G\$fZQ1P!'8K%O2S;_Q!#HW%O\fZfYfTfS!#Ai$!wD%B!&LF+73!%Qd/3O!%&21;_!#O+%`!#G{&!tE&!sp$!#Do%`!s='O!$ES&|f0O1i2}1en11212Y12L01!&X5$}1112X!uO$Y!v,%!#8nJ_Q!%yT3!%y96ei2~2EF!s5$~!#8n&6gO1Q!#8iL!t9J!#8i&fVQ!#88,!#6O$f0!#5p'6n!#As%aO2!|//!%a4+fU!sg6W!s\$!&o>$!s[7Q1PfVQ!%ad%!#i}%!sk0f0!'>}$!sc1f=Q4{f!&+%$g03Q;!s2$!'Po&\fUO2S;!#5J%!#7h%bO!#9H36~fWO!%aZGoO!#8r%;aO2S;c!t$0cO!%aR=1O!#9T+70!#9T'd!#5E%e!#954!tG0]!se-6\!vA+!#6Y/;d!#6Y/!t&&O2Q;e!#6K0!s@&!%:J>!{o$!#;T'_!t~+!$cL$S;gO2Q16Q;g!vT0Q1}Q!sI&!$YN2!#<6%S;h!vO%;h!#7+3!#<Y&!#:;/U!xa/!#7+&!#<H'!sP';ZQ7!'Pp+;[Q11Q7!'>o$tQ!$eQ&!#9z+Y!#9z0Y!vG'8!#<s1!s@&!vG&9iQ16Q9h!ui4!$f1%!%2057{f!y?$!'M&$S;j!us&j!us5i!us5!#<'&!us1!#<A'!us+^Q80!us,]!uY$!$\,&3MQ3J!xR'!}o$kf_!#9>%!x3%!%XD%Q13Q8?Q8@Q;kfdQ8BQ8C!%U^2Q!%UYU9T!%UQB;k!%UQ&!#:g~!#:gxJQ6i!vv&lg03QdfVfUfPfO!#:C$BQ6i!#\U2!|c$!#\U+mO2g03SA!s_1!#6</!&&O&jO1Q;!%e-';lO!#5f,e!sZ3!#3?%j!sU:!#:~'~f0O1!#:yfzQ4tQ6@O2Q6BQ!&GK2Q!&Fz6eQ5Z!#NJE!t-&_!#<+'4UQ6V!&Y/S!sZ$!&OG/6X!&O<=6WO!&Nf<6!'1_$!#Rm'5uQ6WO2S;n!&F0=WO!&F01;n!&<VI!t%$!#9r&S;pO!&XC<!sC%!&XC2;q!#Tt$pO!#Tt25uQ;qO2Q!t,$!&XCA;q!#X:/!ss&!#X7=o!#[AIoO!&XCteQ5Q!ys/OQ4{fP!tX%4{fO!#:q%g03Ta!}-$2!#_oD!&jj1!&FM+Q4{fR!t&+!%\%&!#EF%rO1S;s!&sPT;s!&W74;!%z7$S;t!zy>;rO!&VaN;r!#3&'t!#3&,!&sP4;rO2S;u!{I=!sp$!{I1u!{II!t%%!&;$';!&;$5!&sP'!sC%!&sP2;x!{I%!&:c45UQ;xO2Q;!&:c<!&sP';x!{I0!&:cC;!&:cI;v!{Ib!&s56eQ5KQ4XQ5dO2!{Q-!&s?$15!s;04\Q4]Q5P!{X$V=!s3$NQ!'/=%j!'S^&S;y!#>j%3pO!#FL,3u!#Ev0S;zQ1t!'S}';{!'UP,t!#B;+3vO2!sb$!#@+&S;|Q1y!'b]';}!'UN0!$t{$Q3x!#BA/S;~Q1}!'T'&S<0!#BG/4!%M5%4!%M50S<1Q21Q!'TH&<!%M;33Tf!s?$3!#BB2S<4Q22Q!s?&S<5!%M:23WfSO2S<!#Ua%<6!s`,7Q1xQ!s?&S<8!sZ-Z!'U%$!s>$9!s>$!#U=&UO2S<:Q!'U:$16Q1I!$7t%4Q4!&2#'<;fOQ3_Q3b!s_,ZO2S<<Q3dQ<;fTQ2TQ3E!#C8D!%DlU9TQ2nQ!%E`,!%CHA2u!sS,!#C~=<;!#C~/!'U8~!'U8=Q;yQ;zQ;{Q;|Q;}Q;~Q<0Q<1Q<2Q<4Q<5Q<7Q!x9%!x#+!wu&4Q1aQ6mO2!wb/!wX%!sB%;XO2!w`,!#9F$ZQ2aQ9C!%P=$g03WU!s-%X>Q11Q!$o}%O2Q9FO3!%Pb/3~Q4!'6Z$!%PY$Q!%PT8!%P';2O2f2!%Ow,!s2/!y>+!%OmE!%GJD!%CP$4?!%K7&;O2S<=!%HV'!%E1e<=!%E1P?Q2ug03X_!ts&2t!%J4,!%DnB!s+$ZQ!#>N+!'j-'f1O2O3Q3!%%n$aQ5L!'2w%!#6+0pB!%A1+f0Q3yf]O1Q7_fDfEO4!{i~!{iJO6O6!'C;+O!'8>$fKfJfIO7S<>O1S<?!#HwLt!'SM$Q4WQ4KQ!'R_$!'AK-Q4^Q4K!{0$!sX%!'A'14Y!&rY;4YO1S<@!&\1'S<AQ4oQ<@!#na$<@!#<j0!&rY$<B!&rY+<B!sb$!'@DG!'?v-4Yf0O2S<C!'?v9<C!'?vE!t{+58!t{6S<D!tj$!'L:6YQ<DO!'?v?4Y!#@P%<D!'?vwQ5EQ<C!sf$!'J[B!'[j6eQ4NQ4OQ4PQ5H!#w+K!vj&U!sc,<>!sc%!#H:%!y~'<>!y~7<?!yy+!'HL/!ss'4KO1S<EO1O1S<!$yU&5!v|$!'XL+!wI'K!zS9!se%!zK&G!xN$!+O}%<E!zK8H!zK-H!zKM!'Gi'<F!#V<+!u|&}!yE0!'S_$<I!zh;I!zhG!u@'!zh%!u@2S<J!zh<KQ<J!zhBK!zh'J!zh}I!zhH!'1d-MQ1a!#5J&O1S<KO!#~<M!'j2$<>O2Q!s_7S<LeQ<LeQ4FQ4Q!{aH!+wu$5H!v~%!tt+GQ1a!'S/&!%5F6ei304HlenpB2130i312Hr!s2$1i324HCHK!s4$2!s+%i336HCINFO!s6$3i343HCM!s3$4i352_HpB0135!s+$2!#9i11!#:71R!sL$3!sL+1!sL>4!sL=i363HFD!sM$6i373HOK!s3$7i383Hb1!s3$8i393Hb!sz$39i3:3cap!s3$:i3;3put!s3$;i3<4obuf!s4$<i3=4res!sB%=i3>2!su&>i3?2!st&?!tv$2o").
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

Theorem ZRepro_Pump_l1_raw_holds : ZRepro_Pump_l1_raw.
Proof.
  unfold ZRepro_Pump_l1_raw, ZR_PumpSucceeds.
  intros x enc flush cap Hx Hdef HF Hcap Hcap32.
  assert (Hxn : 0 <= zlen x) by (unfold zlen; lia).
  destruct (zr_emitter_l1_raw_frame x enc Hx Hdef) as [HBy _].
  pose proof (ZReproG6RawLen.hrawlen x enc Hx Hdef) as Hlen.
  assert (Hln : 0 <= zlen enc) by (unfold zlen; lia).
  (* reduce to the Z_FINISH run *)
  assert (HFIN : exists y, zr_inflate Z_FINISH (-15) cap enc = Some y).
  2:{ destruct HFIN as [y Hy]. exists y.
      destruct HF as [-> | ->].
      - apply zr_inflate_transfer;
          [ unfold Z_NO_FLUSH, Z_BLOCK; lia
          | unfold Z_NO_FLUSH, Z_TREES; lia
          | exact Hy ].
      - exact Hy. }
  (* the STRICT decode success — q5's landed ZERO-PREMISE final
     (ZREmitDecode.raw_body_strict_holds; the former in-proof
     derivation via Gap7Bridge + EnoughFitsB14 is folded there) *)
  pose proof ZREmitDecode.raw_body_strict_holds as Hrawstrict.
  destruct (Hrawstrict x enc Hx Hdef) as (rem & EDS).
  (* open the driver *)
  unfold zr_inflate.
  rewrite zr_init_m15.
  unfold zr_inf_call.
  match goal with |- context [inflate_model ?a] => set (A := a) end.
  set (Q0 := inf_st0 A).
  set (C0 := inf_ctx A).
  assert (HC0 : zr_cflush_ok C0).
  { unfold zr_cflush_ok, C0, A, inf_ctx. cbn [n_flush g_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  (* totality at the entry record *)
  assert (HR : ReachSt Q0).
  { apply (reach_entry_fresh zr_rz0 zr_ri0 (-15) A zr_init_m15).
    - reflexivity.
    - exact (zlist_bytes enc HBy).
    - unfold A. cbn [g_avail_in]. lia.
    - unfold A. cbn [g_avail_out]. lia.
    - intros j. unfold A. cbn [g_outbuf]. cbv [zzero zconst]. lia. }
  destruct (inflate_model_total_reach DynTblOk_holds A
              eq_refl eq_refl eq_refl HR) as (r & Hrun & _).
  (* the entry band at Q0 *)
  assert (Hentry : zr_body_entry Q0).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
             (conj _ (conj _ (conj _ _)))))))))).
    - exact (zr_init_brwf enc HBy).
    - unfold Q0, A. cbn. lia.
    - unfold Q0, A. cbn. lia.
    - reflexivity.
    - exact Hcap32.
    - reflexivity.
    - unfold Q0, A. cbn. lia.
    - reflexivity.
    - reflexivity.
    - apply zr_haligned_bits0. reflexivity.
    - exact (zr_init_budget enc Hlen). }
  (* the dec premise at Q0 *)
  assert (Hdec : dec_stream_from_strict (br_stream (q_br Q0))
                   (ob_slice (q_ob Q0) 0 (o_put (q_ob Q0)))
                 = Some (x, rem)).
  { replace (br_stream (q_br Q0)) with (bytes_bits enc)
      by (symmetry; exact (zr_br_stream_at [] enc 0)).
    replace (ob_slice (q_ob Q0) 0 (o_put (q_ob Q0))) with (@nil Z)
      by reflexivity.
    exact EDS. }
  (* THE SELECTION — the LANDED raw-lane head proof, posed here *)
  pose proof BsAsm.zr_body_select_head0_holds as Hsel0.
  destruct (Hsel0 C0 Q0 x rem HC0 Hentry
              ltac:(reflexivity) ltac:(reflexivity)
              Hdec ltac:(exact Hcap))
    as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl'
        & Hr' & Hin' & Hout' & Hwr' & Hfl' & Hws' & Hwh' & Hsn' & Hha'
        & Hbud').
  (* the raw tail *)
  destruct (zr_raw_tail C0 q' HC0
              ltac:(rewrite Hwr'; reflexivity) Hm' Hl')
    as (q2 & HT & Hret2 & Hob2 & Hmd2 & Hwsz2).
  pose proof (zr_iterloop_compose k C0 Q0 q' 2 _ HI HT) as HC.
  (* the driver's own loop, resolved by totality + uniqueness *)
  pose proof Hrun as HrunG.
  unfold inflate_model in Hrun.
  cbv beta zeta in Hrun.
  replace (g_state_null A || g_out_null A
           || g_in_null A && negb (g_avail_in A =? 0))%bool
    with false in Hrun by reflexivity.
  cbv beta iota in Hrun.
  change (inf_st0 A) with Q0 in Hrun.
  change (inf_ctx A) with C0 in Hrun.
  destruct (inf_loop (inf_fuel Q0) C0 Q0) as [s|] eqn:ELOOP;
    [| discriminate Hrun].
  assert (Es : s = InfLeave q2)
    by (exact (zr_loop_uniq _ _ _ _ _ _ ELOOP HC)).
  subst s.
  cbv beta iota in Hrun.
  destruct (inf_leave C0 q2) as [q3 r0] eqn:ELV.
  cbv beta iota in Hrun.
  injection Hrun as Hr. subst r.
  destruct (zr_leave_done_fin C0 q2 ltac:(reflexivity) Hret2 Hmd2
              ltac:(rewrite Hwsz2, Hws'; reflexivity))
    as (Hr3 & _).
  rewrite ELV in Hr3. cbn [snd] in Hr3. subst r0.
  rewrite HrunG.
  cbn [r_ret r_q].
  rewrite Z.eqb_refl.
  eexists. reflexivity.
Qed.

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

Theorem ZRepro_Pump_default_zlib_holds : ZRepro_Pump_default_zlib.
Proof.
  unfold ZRepro_Pump_default_zlib, ZR_PumpSucceeds.
  intros x enc flush cap Hx Hdef HF Hcap Hcap32.
  assert (Hxn : 0 <= zlen x) by (unfold zlen; lia).
  (* supply: the landed emitter face + Some-injection *)
  destruct (ZRepro_Emitter_default_zlib_holds x Hx)
    as (enc' & Hdef' & Hbound & HBy & HFr).
  rewrite Hdef in Hdef'. injection Hdef' as <-.
  destruct HFr as (b0 & b1 & body & ad & Hfr & Hhok & HBD & Htm).
  unfold ZlibFramed in Hfr.
  clear HBD.
  (* Strict supply (Hzlstrict = the strict body_valid mirror) — q5's
     landed ZERO-PREMISE final ZREmitDecode.zlib_body_strict_holds
     (the Gap7Bridge + EnoughFitsB14 derivation folded there): ONE row
     supplies the decode success (now STRICT, feeding the round-3
     head) and the sub-byte pad.  Its existential body is
     identified with the face's by framing injectivity (zr_app_inj
     twice: equal-length [b0;b1] prefixes, then equal-length be32
     tails) — the F4 consumption shape, unchanged. *)
  pose proof ZREmitDecode.zlib_body_strict_holds as Hzlstrict.
  destruct (Hzlstrict x Hx)
    as (encV & b0V & b1V & bodyV & adV & HdefV & HfrV & _ & HvalV).
  rewrite Hdef in HdefV. injection HdefV as <-.
  unfold ZlibFramed in HfrV.
  rewrite Hfr in HfrV.
  destruct (zr_app_inj [b0; b1] [b0V; b1V] _ _ eq_refl HfrV) as [_ Htl].
  assert (HLb : length body = length bodyV).
  { pose proof (f_equal (@length Z) Htl) as HLL.
    rewrite !length_app in HLL.
    change (length (be32 ad)) with 4%nat in HLL.
    change (length (be32 adV)) with 4%nat in HLL.
    lia. }
  destruct (zr_app_inj body bodyV (be32 ad) (be32 adV) HLb Htl)
    as [HbodyE _].
  subst bodyV.
  destruct HvalV as (remb & EDS & Hpadb).
  set (REST := body ++ be32 ad) in *.
  assert (Hlen : zlen enc <= 4294967290).
  { assert (Hxr : 0 <= zlen x < 67108864)
      by (split; [lia | exact (proj2 Hx)]).
    pose proof (zr_bound_fits 15 (zlen x) Hxr). lia. }
  assert (Hln : 0 <= zlen enc) by (unfold zlen; lia).
  (* byte facts through the frame split *)
  pose proof HBy as HBy2.
  rewrite Hfr in HBy2.
  apply Forall_app in HBy2. destruct HBy2 as [Hhd _].
  assert (Hb0 : 0 <= b0 < 256) by (exact (Forall_inv Hhd)).
  assert (Hb1 : 0 <= b1 < 256)
    by (exact (Forall_inv (Forall_inv_tail Hhd))).
  (* the trailer value's range *)
  assert (HAD : 0 <= ad < 4294967296).
  { rewrite Htm. unfold adler_init.
    assert (HV : AdVal (adler32_z (adler32_z 0 true []) false x)).
    { apply adval_step; [exact adval_init|].
      split; [| intro K; discriminate K].
      intros b Hb. destruct Hx as [HxF _].
      rewrite Forall_forall in HxF. exact (HxF b Hb). }
    exact (proj2 HV). }
  (* reduce to the Z_FINISH run *)
  assert (HFIN : exists y, zr_inflate Z_FINISH 15 cap enc = Some y).
  2:{ destruct HFIN as [y Hy]. exists y.
      destruct HF as [-> | ->].
      - apply zr_inflate_transfer;
          [ unfold Z_NO_FLUSH, Z_BLOCK; lia
          | unfold Z_NO_FLUSH, Z_TREES; lia
          | exact Hy ].
      - exact Hy. }
  (* open the driver *)
  unfold zr_inflate.
  rewrite zr_init_15'.
  unfold zr_inf_call.
  match goal with |- context [inflate_model ?a] => set (A := a) end.
  assert (HR : ReachSt (inf_st0 A)).
  { apply (reach_entry_fresh zr_zz0 zr_zi0 15 A zr_init_15').
    - reflexivity.
    - exact (zlist_bytes enc HBy).
    - unfold A. cbn [g_avail_in]. lia.
    - unfold A. cbn [g_avail_out]. lia.
    - intros j. unfold A. cbn [g_outbuf]. cbv [zzero zconst]. lia. }
  destruct (inflate_model_total_reach DynTblOk_holds A
              eq_refl eq_refl eq_refl HR) as (r & Hrun & _).
  (* the driver's entry state, in the walk's zrq spelling *)
  assert (E0 : inf_st0 A = zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap).
  { rewrite <- Hfr.
    unfold A, inf_st0, zrq.
    cbn [g_st g_z g_inbuf g_avail_in g_next_in g_outbuf g_next_out
         g_avail_out g_flush].
    replace (h_mode (s_hdr zr_zi0)) with M_HEAD by reflexivity.
    cbn [s_hold s_bits].
    f_equal; f_equal; first [reflexivity | lia
                            | f_equal; first [reflexivity | lia]]. }
  assert (EC : inf_ctx A = zr_ic) by reflexivity.
  assert (HCfl : zr_cflush_ok zr_ic).
  { unfold zr_cflush_ok, zr_ic. cbn [n_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  (* the header step (FDICT-clear projected from Hhok's 4th clause, F2) *)
  destruct (zr_zl_entry_pos zr_zz0 b0 b1 REST zzero 0 cap Hb0 Hb1 Hhok
              (proj2 (proj2 (proj2 Hhok))))
    as (z1 & dm & Hstep).
  set (q1 := zrq (zr_zist_t M_TYPE dm) z1 ([b0; b1] ++ REST) 2 zzero 0 cap).
  pose proof (inf_iter_one zr_ic _ q1 Hstep) as HI1.
  (* length bookkeeping *)
  assert (HLE : zlen ([b0; b1] ++ REST) = zlen enc) by (rewrite Hfr; reflexivity).
  assert (HL2 : zlen ([b0; b1] ++ REST) = 2 + zlen REST).
  { rewrite zlen_app. replace (zlen [b0; b1]) with 2 by reflexivity. lia. }
  assert (HRn : 0 <= zlen REST) by (unfold zlen; lia).
  (* the entry band at the post-header state *)
  assert (Hwf1 : br_wf (q_br q1)).
  { unfold q1, zrq, br_wf. cbn [q_br br_bits br_hold br_have br_in].
    refine (conj _ (conj _ (conj _ _))).
    - lia.
    - change (Z.shiftl 1 0) with 1. lia.
    - lia.
    - intros i. apply zlist_bytes. rewrite <- Hfr. exact HBy. }
  assert (Hentry1 : zr_body_entry q1).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
             (conj _ (conj _ (conj _ _)))))))))).
    - exact Hwf1.
    - unfold q1, zrq. cbn. lia.
    - unfold q1, zrq. cbn. lia.
    - unfold q1, zrq. cbn. lia.
    - exact Hcap32.
    - reflexivity.
    - unfold q1, zrq. cbn. lia.
    - reflexivity.
    - reflexivity.
    - apply zr_haligned_bits0. reflexivity.
    - unfold q1, zrq. cbn [q_br br_have br_bits].
      change (0 / 8) with 0. lia. }
  (* the stream view at the post-header state *)
  assert (EBR : q_br q1 = {| br_in := zlist ([b0; b1] ++ REST);
                             br_have := zlen REST;
                             br_next := zlen [b0; b1];
                             br_hold := 0; br_bits := 0 |}).
  { unfold q1, zrq. cbn [q_br].
    f_equal; first [reflexivity | lia]. }
  assert (EST : br_stream (q_br q1) = bytes_bits REST)
    by (rewrite EBR; exact (zr_br_stream_at [b0; b1] REST 0)).
  assert (Hdec1 : dec_stream_from_strict (br_stream (q_br q1))
                    (ob_slice (q_ob q1) 0 (o_put (q_ob q1)))
                  = Some (x, remb ++ bytes_bits (be32 ad))).
  { rewrite EST. unfold REST.
    rewrite w2_bytes_bits_app.
    replace (ob_slice (q_ob q1) 0 (o_put (q_ob q1))) with (@nil Z)
      by reflexivity.
    exact (DecappStrict.dec_stream_from_strict_app _ _ _ _ _
             (Decapp.bytes_bits_mod8 _) EDS). }
  (* THE SELECTION — the LANDED amended head proof, posed here *)
  pose proof BsAsm.zr_body_select_holds as HselC.
  destruct (HselC zr_ic q1 x (remb ++ bytes_bits (be32 ad))
              HCfl Hentry1 ltac:(reflexivity) Hdec1 ltac:(exact Hcap))
    as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl'
        & Hr' & Hin' & Hout' & Hwr' & Hfl' & Hws' & Hwh' & Hsn' & Hha'
        & Hbud' & Hck' & Htot').
  (* the check tail — CONSUMED from the LANDED Q6TailPos.zr_zl_tail_pos
     (q6 F5, the ratified Hzltail spelling + ONE nil-fixed-point
     premise).
     q6 ratification (INBOX-1141, F5; folded here from the retired
     Hypothesis site — the analysis is retained, not deleted): the TIE
     premise [q_out q = o_put + o_left] is the LOAD-BEARING piece — do
     not simplify away.  The machine's M_CHECK update span is
     [q_out - o_left] ([q_out] being the SAVED call-entry avail_out,
     frame-preserved through the walk by q6's frame lemmas), and the
     tie pins that span to exactly [o_put] = THE WHOLE SLICE.  That
     makes the value equations STATE-GENERAL over arbitrary [h_check]:
     the machine compares [upd_check h_check (whole slice)] —
     byte-for-byte the premise's LHS — at ANY premise-satisfying [q],
     honest [h_check] or garbage, so no honesty premise on [h_check]
     is needed (the premise carrier contains the fact it seems to
     omit).  DROP THE TIE AND THE STATEMENT IS FALSE at partial-span
     states (the machine would compare a span-update while the premise
     speaks about the slice-update).  Vocabulary ratified (q6 pt 2):
     [be32] for the zlib adler trailer and [zr_le32 ++ zr_le32] for
     gzip crc/isize match the face constructors exactly; [crc32_z]'s
     (false, 0) flags match the model's call shape; the ISIZE mask
     [Z.land (h_total + o_put) 4294967295] is the machine's own
     spelling with the tie again pinning [o_put] as the this-call
     span; the pad decomposition (remb ++ trailer bits, |remb| < 8)
     is the right shape, its suppliers emitter-side (now the interim
     strict rows / q5's stage-2 siblings).  Minimal conclusions
     correct for the (c)-face (q6 pt 3): no [ob_slice] export (the
     pump concludes EXISTENCE, not identity); ret/mode/wsize are
     exactly [zr_leave_done_fin]'s demand; the [zr_ic] pinning is by
     design (pump wrappers run at the one-shot ctx).
     THE AMENDMENT (q6's own o_put = 0 falsification, INBOX-1730,
     option A ratified): inf_CHECK skips the update at wrote = 0 and
     compares the RAW [h_check], so each landed tail carries ONE added
     premise — the running check is a fixed point of the empty update.
     Discharged HERE from the entry pin: zlib's post-entry h_check is
     adler32_z 0 true [] (Q6ZlibEntry:49 canonical form, threaded to
     q' by the head's h_check-preservation conjunct), a canonical
     AdVal, so Q6TailPos.adler32_z_nil_fix + adval_init close it. *)
  destruct (Q6TailPos.zr_zl_tail_pos q' remb ad
              ltac:(rewrite Hwr'; reflexivity)
              ltac:(rewrite Hfl'; reflexivity)
              Hm' Hl' Hwf' Hha'
              ltac:(rewrite Hout', Hsum; unfold q1, zrq; cbn; lia)
              Hrem
              Hpadb
              HAD
              ltac:(rewrite Hfl', Hck', HS;
                    replace (h_flags (s_hdr (q_st q1))) with 0
                      by reflexivity;
                    replace (h_check (s_hdr (q_st q1)))
                      with (adler32_z 0 true []) by reflexivity;
                    unfold upd_check;
                    change (0 =? 0) with true; cbv iota;
                    rewrite Htm; unfold adler_init; reflexivity)
              ltac:(rewrite Hfl', Hck';
                    replace (h_flags (s_hdr (q_st q1))) with 0
                      by reflexivity;
                    replace (h_check (s_hdr (q_st q1)))
                      with (adler32_z 0 true []) by reflexivity;
                    unfold upd_check;
                    change (0 =? 0) with true; cbv iota;
                    exact (Q6TailPos.adler32_z_nil_fix _ adval_init)))
    as (n & q2 & HL & Hret2 & Hmd2 & Hwsz2).
  (* compose the run *)
  assert (HIall : inf_iter (1 + k) zr_ic
                    (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap)
                  = Some q').
  { rewrite (inf_iter_add 1 k zr_ic _ q1 HI1). exact HI. }
  pose proof (zr_iterloop_compose (1 + k) zr_ic _ q' n _ HIall HL) as HC.
  (* resolve the driver's loop *)
  pose proof Hrun as HrunG.
  unfold inflate_model in Hrun.
  cbv beta zeta in Hrun.
  replace (g_state_null A || g_out_null A
           || g_in_null A && negb (g_avail_in A =? 0))%bool
    with false in Hrun by reflexivity.
  cbv beta iota in Hrun.
  rewrite E0, EC in Hrun.
  destruct (inf_loop
              (inf_fuel (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap))
              zr_ic (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap))
    as [s|] eqn:ELOOP;
    [| discriminate Hrun].
  assert (Es : s = InfLeave q2)
    by (exact (zr_loop_uniq _ _ _ _ _ _ ELOOP HC)).
  subst s.
  cbv beta iota in Hrun.
  destruct (inf_leave zr_ic q2) as [q3 r0] eqn:ELV.
  cbv beta iota in Hrun.
  injection Hrun as Hr. subst r.
  destruct (zr_leave_done_fin zr_ic q2 ltac:(reflexivity) Hret2 Hmd2
              ltac:(rewrite Hwsz2, Hws'; reflexivity))
    as (Hr3 & _).
  rewrite ELV in Hr3. cbn [snd] in Hr3. subst r0.
  rewrite HrunG.
  cbn [r_ret r_q].
  rewrite Z.eqb_refl.
  eexists. reflexivity.
Qed.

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

Theorem ZRepro_Pump_l9_gzip_holds : ZRepro_Pump_l9_gzip.
Proof.
  ltac2:(KReplay.run1z (kr_t_Gap7WrappersD ()) [] "#1@ap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4g001lS10g001NS11O1Q10Q!s-%1Q11g03YBS12f3O1g008hS13g03ZSS14!sP'O1S15g03[5S16g005VS17g00;7S18g0064S19Q19g006YS1:!sX%;O1S1<O1S1=Q17Q18!s%-!sI&>!s,%?O1S1@f4O3g03\HS1A!tH'f3O2S1B!s?%j!tr&4@S1Cg00_6S1Df6!sL%Q1Cf4!t64!s%h?O1!s$QS1E!s1,FO2g00]QS1Gg00^6S1HQ11f8O2S1IO1Q!uA$4\S1Jg00^VS1KQ1IO1O2!wc$0EbS1Lg00P9S1M!x'&M!u}$PeS1NQ11f1O2S1Og00QCS1P!vV$g00QaS1Qg00RES1R!s;'S0S1Sg00SOS1TQ1Tg00SoS1Ug00TOS1VQ!sQ&Q1SQ!sG$Q!sB$U3S1W!t^%VhS1X!yQ$JO2S1Yg00XMS1Zg00U^S1[!sA$:O2S1\O4g00WKS1]O7S1^g00WkS1_Q1TO1Q1^O8g00YX!tA,UO2S1`g00Z:f0f2g00ZlS1ag00[FS1bg00[fS1cO2Q13Q!s6$\Ff0f2O2Q1cO3dg00]2!ti%f1O3O4S1di204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123S1e!su$CQ1Jf0O2S1f!s3&!w9$gpB1000pB1!sR$hf0Q1KQ!xM%:O2O!w`$i247__arith!t1$4i254cstr!s4$5!sv%Q1Df8O!s{$ieQ1ig03^<f9f5!yR$=VS1j!}l,0!x;'3eS1k!v&$5Q16Q1=Q1@f:O3Q!|N-!u+$lO3Q1k!t9$Df0O1g03_fS1mQ1@Q1Df:O1O!vc$kg03a?S1n!~y%!sZ$fg005:S1of0!|l$9!s%4!~F$p!{S%q!{\'rO1S1sO2O2i261b!vn$6S1tf0O3S1ug03a`S1vQ1=f0f:O3O2!sR%73enc!sT$7O2Q!um5Q!uh5;O3Q!uY4Q!uT+;!uT+Q1uQ!tA';!tA'!t:%!t883Q15g03c6S1wf:Q1@f9f;O4!t;$i281y!sb$8O2f0!tm>=!tmA=!tm8=!tm'!sw6>!xP1!yL$x!t-/1!t-/>!t--!xF%tf1O3S1y!t;&1f>!t;%!uz<Q1wf>!uA$f?!uu&!up/!tl1@O3Q1B!t]/4!t]/A!t]64O3S1z!t]&4fA!t]'!sg'5!sg/B!sg65O3S1{!sg&5fBO3!uDBBQ1@fAfC!uD6!t@$7!t@/D!t@68O3S1|!t@&8fE!t@%!sG-9O3S1}!sG&9fFO3!t_@FQ1@fEfG!t_6!sx';O3S1~!sx&<fIO3g00JXS20!wF0JO!sz%3Q15f0!y?/>O2S21O3i291o!t0$9f9!sG/IO2S22fEO6!tg&22!sE/=O2O3g03GeS2!t2%!u<'5Q!#>j+!sU+0f0fKi2:1ln10112900021012:00i2;1e!tQ$;!t0/JO2Q21f0!tO&!s<'!{X%!s7,Kf?O3Q2!}'+fL!tK,!|o5N!x,'!{W'2fP!wTBPQ1@fOfQ!wT2S24i2<3HFrpB112<i2=3HBy!s3$=i2>6Hbound!s6$>i2?4enc'!sc$?!tg&L!tg/M!tg'!xP'MO3!tq&NfO!tq:k!v#/Pg00DeS25!#CN$dIQ1=O1S26Q!s9$f0Q!sA'e`S27g026WS28g03g0S29g029VS2:Q1JfQO4O1Q27Q1DfQO1O1O3!s$%g03hDS2;f0fQ!#7I$@4bod!#5R$@Q24!#5S4!tl&R!tL%Q!t]3Q27Q28Q29Q!tI%S!tI-S!tI/Q!tD$S!#5]-!t%&S!t%31!t%9T!t%-T!t%31fT!#3,ATQ1@fSfU!#5K8!tZ&U!tZ33!tZ9V!tZ-V!tZ34fWO2g03io!tT,2!{-%!tn6!#;\F3O3Q!#8e'!t|,1!w[J3!t|-3!t|0!#:G%!tR%b!tR&b!tR,4g03kTS2<!ts0bO1O2S2!z]$>g03l4S2?g03mWS2@!#:P$L!sT$O2S2AQ1AQ2=g03o6S2B!so3f4f0O4!#4<%oVS2CQ1HQ1bf0O2g00aYS2DQ!s%7g00b8S2EO1O1S2FO1S2G!#I+,2HO2S2IO2i2A3rem!x^$A!#<v$!#>g%@!#>o&O2!#D'$i2B1x!~P$Bf0fYfU!yi:!wyG[!wya[!wy-[!wyO2>Q!w9'Q!w46\!w4'Q2I!uu&!v3<!ur\\!ura\!ur-\!urn]!urL!#3O?ZQ1@fYf[!#3O5!vCO^!vCa^!vC-^!vCn_!vCF!uWI_O!#FY/2O2S2J!uf42!ufJ_!uf-_!ufn`!ufD!x{@^Q1@f]f_!x{>!v74a!v714O2S2K!v744!v7Ja!v7-a!v7nb!v7>!uK6b!uK15!s`$!uH15!uH3!#>#9b!uH-b!uH4y!uHA?Q2@f2O!#9y/L!u\=c!u\<!xe@b!x6$fc!#MXCd!v517!v568!v534!v59e!v5-e!v54z!v5F5!v5/!v2=f!v2>!u009!u035!u09f!u0-f!u04{!u0F6!u0Ig!u0:!x:@fQ1@fefg!#DG?;!ua37!ua9h!ua-h!ua4|!uaF9!uaIj!ua<kQ1}!t6F:!t6Ik!t68!vo@jQ1@fifk!vo6~!tgF=!tgIn!tg9!#SH1nO!td%3!#SH3BO2S2M!tm&!#SC1mO2S2Nfi!#SC+N!sE/A!tE%!t$%!te'!#S>;o!#S94!tB$!#S4/nO2Q2M!#S42nfBO!#S4/ofC!#S40p!wE0!tD'!zk3A!zk9r!zk-r!zk%S2OO3O3S2!#S]BrQ1@fqfs!xS2i2C4HeqVpB112Ci2D4encV!sD$D!tq/p!tq3@!tq9q!tq-q!|^0!u{-q!u{HB!t09s!t0-s!u{'QO3S2RO3!uO&7!st5OQ!vH'SfK!w|0Q2SQ2P!#L>$nS2T!sZ$!s]'PQ!t&%UQ2RQ1ag00elS2V!#h7$Q26O2O2!xt%!#6h-!si%O3S2W!s<0UQ!ts$!~S$!sA2!t<$Q!ui9t!ui-t!ui'XO!#RJ%fCQ2X!#4a$!xn>tQ1@fsfu!~C5!tW7T!tW9w!tW-w!tW'Y!tW+FQ2Y!xZ%!sv-!vJ&!t%+U!t%9x!t%-x!t%'ZO3S2[!s_&GQ!s6%\!}+'!wM,[O2!s1'\!~J%0!sD-!sd$V!tE9y!tE-y!tE']!wj$2V!t3%f0!so0I!so9zO4O1S2^!sr&zO1O1S2_O3S2`O3O2S2aO3i2E1n!wA$Ef0g041DS2b!#ns%VO2S2c!t9']O2O2S2dg041[S2e!u9&]O3!ur+2d!tf0H!sD%!ut4`!uA-Q!t<+XO2S2ff0!vW,!sk$J!uS9{!uS%g!uS&{!uS%hO3S2i!uS%j!yi&Ef0!t3+Q2^!t,,_!uG%kQ!uB$Q2^Q2_!uC/!tg'WO2Q2kO2Q2a!u@+2j!u86YO2!t8-!t~1|!t~%l!tM,!u-$|!u-%m!tY%nO2S2of0!u06fJ!s`,i!sT%p!u/%fJQ!ui$!u--2f!tV-g!s_,h!#Bb%2p!zO7Q2lQ2m!z#0!tM,ZO2S2q!uU<}!uU%rO2S2s!uX0}!uX%tO2S2uO2S2vO2S2w!t$,LO2S2xf0O2!um/n!w\'!tb&!uT+o!s`,KO2Q2nO2O3g00`n!sH'qQ2x!#;:%1Q1KQ2qO1S2y!s1$xO1S2z!sW$bWS2{!u`$1!s`%O!sT$!s]$!#3+$2Vg042:!sp+!#]-$Kf0O1!t-%2Vf1f0O3g042W!s1$!u:'8!s+$BS2|!t^$yQ1a!uD$yO2S2}Q2xQ2z!s:'zO2S2~O<g043:S30!u>'!vB$2xQ!vP$3!tA&11g00<\S32Q2yQ32!uL$sO1S33!s1$uO1S34O2S35O2S36Q32Q2zQ!s4%7O3S38Q!um@|Q2wQ36g00cZS39!u~%!sV'!$+P$43aS3:!s\$!s%$32g044AS3;!uc&2}Q2vQ35Q!sf7Q!sa1Q3;Q2sQ33!v,&3!z>$uQ34!s7'4O2OBS3<OBQ31Q37!s|L!w'$2~!tZ'<OBO<f0O4Q38Q1G!{/9~!{/$3=O2S3>O!#~'%!sz$>!#D{$!s^&f\O2S3?!sH0?!sH0!{f%p+01A!{i$3@O2S3A!sX0A!sz1PO2S3BO1S3C!sK-BO1O2S3D!ub,!$+8$BS3EQ1Mg02aRS3Fg02b>S3G!#lP$WU!s-%X>!s-%2nS3H!$07$2g02bgS3I!ts$DQ2E!t/%JO3Q!s;&EO2S3KO3S3Lg02cPS3MO2Q1LQ1MO1O3S3NQ1!$,O&2d<S3O!wI$!s+-!$,a$4O2f4g02_GS3!$,`$O4f2Q!s2,!s[+!s8%f4!s_&3O2O4O4Q!$->%Q1Q!$,a6Q!$,x8Q!$,s&fKS3Q!t\$\Q!s/&!$,g$>O2!s1'pO2S3RO3S3S!~u$fnS3T!sT19!vV&S3UQ3SO3O4Q1]O7Q!$-:'!tT>!tI$TQ3U!s[&O8Q1`Q1d!$,W$!$,K$!$,B$pB0123i2F4__x!s4%Fi2G4__x!#3Z$Gi2H4__x4!s4$H!x}/!#4Q%32f0Q32f2f3O2S3VO2Q32f1Q3V!#V3$3Q11f1f2O3!$-%-!s+$F!s+$G!s+$H!$-8,!{+,DO1O1O2!#35%!|J6!sK%4!sK2fRO2O1S3W!s8,`O2O1f5O5!$/$&I5cstr2!s5$Ii2J!s5$!v5%Ji2K!s5$!vJ%K!$/M$i2L4HLL!s:%LO4i2M3HLL!s5$M!s+;Q!#C#,!#k_$!s0$G!#@/$TfVfHQ2]Q2]f0f1!#Gf2fVfH!#M_/!sQ%!#~#'!sO,WfI!sO2`Q2`!#G2AzQ1@fyf{!#V@?YfK!t$2!#=M$rQ2tO3S3XQ3X!#LE0[!t80!s\1!#Jn&\!#B?7p+01@!#E`+!s5%!#Ec$3!#Gx%!sm10Q!s>%!u_,!#TO8!#_0<p+01B!#V&9!#J+2^!u'<B!u'1B!u''Z!#J2'2Q3Z!tv%!x~-_!x~+!#F/$!ws>p+01CQ1@!t,$!{[&!#~W03[i2N3HLb!|]$Ni2O4HeqT!s4$Oi2P5Hval!#R?$P!#RE&Q5body!#RF$Q!wu>!#KB%Q3=!#B?%~!#R2+S3\Q3\!wHC?Q2@f]O!#XqFp+01A!wYJ]!wY<A!wY$3@!tq%]Q3]!wC2^O2S3^Q3^!u1H`!u1LD!u16Q3[f2!t%;b!t%LF!t%0!sn3c!snLGf1!sn'!#zU&1O2Q2HO2!zBCG!zB&Fp+01H!#3@7!t_+e!t_LIf3!t_34!t_'!xF2KO4!x_$!xe&f0!}//L!zU%!y;2if0!s:,g044dS3_!$@C'p+01N!#<X$`Q1o!s8,!$>i9!s%G!#]+$!s$BS3aO1S3bO2S3c!#Hf&!uc1NO4S3d!{_&1f2Q3dO3S3eeQ3eQ30!vL,9O2S3f!x0&oQ1KQ3fO1S3g!u;$pO1S3hO2S3i!#HV+2CQ1KQ1og045?S3jQ3fQ3g!#F~&g!wE$Q3h!s7'!se$kO<f4O4Q3iQ!#JQ'!|\%lO2S3lQ3l!#Ls-3lO1S3mQ3mO3S3n!#IzB3lQ3m!t>'mO2S3o!s:&3oO<f=O4Q3n!#F7&bf;O2S3pO!#FY-!u_$qO!#F\,nO2S3r!sK0rO1S3sO2Q1eQ!$Fo$!x`$T!zI%KO!#>Q$4!#>90R4HLb!#>9$Ri2S6Hpad!s6&Si2T8heq_CRCV!s8$Tg045a!$5k'!x8%3!ys0g046<S3tO2p+01J!#Cf$kQ3`Q3cO2g047Q!$6a$p+01OO1!{%%C!$6x'!s=&O2!zd'8!s+$!$Nr+3uO2!yk9PO4S3v!yk+4Q3vO3S3weQ3w!yk&3p!ya+3q!xj&x!yQ5Q3jQ3pQ3q!w{'q!yL+!yA$6O4Q3x!yA,3rQ3r!y7+3sQ3sO3S3y!y/DrQ3s!t2'sO2S3z!s:&3zO<f?O4Q3y!y/,=O2S3{!xb0{!#Lb0pO2S3|!sH0|!sH%k!~v0U!s;%o!s5,Q3bO2!$;P$!s8+uO2f6!s^0W!#3V$}!sa,X!sa+!#PG$EQ1MQ3FQ3G!s5$!#Lp$FO2S3~!s:'JQ3KO3S40O3Q!#Ly14!#6<$MO!#Ln62O2S42!#L`-S43f1!s5/!#LR_!#Kh&;O2S45Q1ZQ!$SS$3uO2S46!#K:%S4!#Kr,!t3W\Q1ZQ45!#LfR1ZQ!tR-8O8!#LkB!#Lc$!w^&1Cf!u?'9!s3$!$TH$Cf2!s<&:!#L3'!#L91f0!}R0Z!yP%!s2$YO1f:f{O!#3Y$4i2U2H!$TL$Ui2V2H!#pf$!#Zu$2n200100001012!s/$0!#KL/!#41$!#4#$!#3s$i2W1H!s1$Wi2X3Hx!$TE$X!zd,M!zd&!~n9OO4S4;!~n+3Q4;O3S4<eQ4<!#9[/:O2S4=!#9[-4=O1S4>!#3$$4?!#3$84=Q4>!tI&4>!#3$05O4Q4?!#9C2mO2S4@Q4@!#9C-4@O1S4AQ4AO3S4B!#3:B4@Q4A!tD'AO2S4C!s:&4CO<f>O4Q4B!#3:+<O2S4D!~p/4DO1S4E!#3=-oO2S4F!sK0FO1S4G!sK-p+01SO2S4H!sN0H!x~%!#9h&K!sS,U!$Y\&!y4%!s+$J!x`AQ3`eQ3`g048nQ28!t2$c!s+$L!~A+I!#8<&!#^|$:IS4JQ11f0p+01QO!#}o$!#:?,R!#:?-RO1Q3t!#5f,!#3[$KQ1of2Q!$Xb$p+01N!si0T!si/U!si&g04:`!sM0VO!xA$!t]-WO3!$U%$1S4L!|i-BS4M!sh$;9!sh0W!sh4XO3Q!sa1f0O3i2Y5lemma!|o$Yg04;j!tV0f1O2Q4Mf0f6f5O2i2Z3HxF!w'$Zi2[2_H!s`$[!s+$Z!}W20!}W,i2\2H!$[g$\!s+$6g04<L!wF$O1e!#=r$!vg%4!|K$!$fe%!#Dh33a!#DR14NO!wA$OeQ4O!}v9QO4S4P!}v+5Q4PO3S4QeQ4Q!}v&4D!}l+4E!}d&R!}d:DQ4E!|F'E!}d17O4Q4R!}d,4FQ4F!}Z+4GQ4GO3S4S!}RDFQ4G!t2'GO2S4T!s:&4TO<f@O4Q4S!}R,>O2S4U!|]0UO1S4V!}R/qO2S4W!sK0WO1S4X!{+/:!wC%:Q4N!s=%!#=9-WO1!s>$O2f!$cY%f<!sV%=!sV&1!u#$!#<j242!#<K0Y!#<KC^!#;`_3U!#<b+1FO2S4Z!#;k3!#<_[!#aj'!sr'g00Y4S4[!u@<!szAg00VAS4\!t~&4NO2S4]!#=6'^O7O!#=:Sf!#=#$1FO!#=1$f3!xR/3O2S4_Q1of3!x=&!#=I1!#=O3p+01X!xs&[!#I|$Rp+01S!#5'$!#ah%!#=;$!s+$W!~h+1!#=AP!#E62Q!#E60Q!z@+g00`PS4`Q14Q2<g0000S4ag020ZS4bO2S4cO1S4dQ1AQ4cQ2BQ4aQ4bg04=mS4eg04?AS4fg00keS4gQ1JQ!#kP%!tK$JO5S4hO4O2Q4d!#UI=4Q4cQ15f1Q2<!t0%!$3V%4Q2<!s%,!w^$O2S4iQ!tk%jQ4aO2S4k!sw'O2S4lQ15g04@VS4mg04AjS4nf0f!w6$V!w1&!t6$!s\+!t;%2<Q!sw$!tW,i!tW&1!tK+!s4%1b!t1$1b2S4of1g04CGS4pO!$a9/6O2!{B$!tg&1S4qn!#7w&2!#7s$]2p2i2^3reti2_2z0n200112]00012012^12_i2`2p1i2a1i!sE&`!sE']12ai2b2p0i2c2s!se'b!sF'`12ci2d1pi2e3out!sF&d!sF'b12eS4rQ4q!$6B$B00021!sH%i2f1zi2g1s!s\0112f12g!sY8!#ZB/!s-$9g04DhS4sQ4hQ2:Q4eg02UNS4t!zE'!za/Q2:g0306S4u!#Da&!s[$nQ1cQ4uO>g04FIg04GjQ4eQ4hQ1@f0g04IHS4vQ1!yN$4hO2S4wg04J`S4x!|s$fsO!#Ej9SO4S4y!#:r'7Q4yO3S4zeS4{Q4z!#:u&U!#:u+V!#:u%|!#:u9UQ4V!#9i&V!#:u09O4S4}Q4|!#:x,WQ4W!#:x+XQ4XO3S4~!#:xCWQ4X!t5'XO2S50!s:&50O<fBO4S51Q4~!#:{+@O2S52O1S53!#:Y+52!|A$54!#:~+sO2S55O1S56!sN-5!sN%7!#3_2X!s>%8!#Q704NO2S59Q1kQ58!#J=+X!#J=%!#Q}3Z!sl%:!sl,[!sl+;!#6p+!u9$<Q1of@!sC&=!t^3\!#5?$C!s5,!t@';!sk&BO2S5>Q1ofC!sk&?!w,$!#RR$!#<a'1O!#<Ld48!sH+!#:v<48!#:9$!#:7@!#:-%4!vr$4KQ4:!#9e3123!#\R'`O1fAfBO3!#9I$i2h2H!sp%h!#Ov$!#9O>!#9umg04L8S5@Q!~`-Q!~[%R!~[/R!~[$Q!~V+P!~V1S5AO1S5B!xI%5B!xB&e!xl,5@f0!xi'!s2%!sJ+!~#%!}-%!{z%53Q54Q56Q!{6%58Q!zj%!sq$p+01V!so$!s0$Q1F!zo&5:Q!zK%5<Q!z7-!z~%!sV'Z!sV';Q5>Q!yq&!#Y}:GO2Q!#Yl5!zB+!#ChE!#AK?Y!#BG/S5C!#Xwf!#D2&S5D!#E4f\!su+E!|;F5D!#CNVg!#Ye$!#CN&3!#Yb$kQ4_!s5$!wy&!#CDB!zi&a!#C?$^f6p+01Y!xm%!#CA-!|p~!|p9MZS5FQ!|1%G!{i&G!uK&!|1/F!|1-!s2$!sJ,1!#;d8TO4S5H!#;d'8Q5HO3S5IeQ5I!#ZP/?O2S5J!#ZP-5JO1S5K!#;s$5L!#;s85JQ5K!tI&5K!#;s0:O4Q5L!#ZP2rO2S5MQ5M!#ZP-5MO1S5NQ5NO3S5O!#<&B5MQ5N!tD'NO2S5P!s:&5PO<fCO4Q5O!#<#+AO2S5QO!#OW,5Q!#fd0tO2S5R!sH0R!#fd6Y!#HT0Y!#;&%!sM-JO2S5S!sI$J!#XM%S5Tf7!sm0[!sm1\!sm3fA!sE$fA!s=%5Tf<!s?&C!s?%D!sV&!#;91!#Pi%!#3z'!}=;!#3zD1Y!~4+!sVE!#Nr'!uf$!$2g%7!~>;Q5Tf0!||D0!||H0!#MeT4u!|S'o!s2&!wm&e!}H/O=S5V!#;:5SO!#;:,S!#;:1Q!#;:0f0O2S5W!t9%5W!t54Q5!#fG%S5X!sK&X!sK'i2i1j!ui$iO:g04P]g04R>S5Y!u4$1g04S]g04UCf!~X%bg04VoS5Zf1!uT%!s:&XSS5[!s:2Z5S5\!s:%!$O@$jg04[VS5]Q5]!tm$3Q14Q5]!t6$]6S5^!$gW$AQ5]!u#%_O3g04^[S5`g04`1S5af2!%</$O2i2j1r!u3$jO2Q1jQ!t#6Q5^f3O1Q5_O3Q5`Q5af3!sf'!sa%!#P{@l!s/&5]!s5%O1S5bQ5^!%6>$AQ4lQ2B!#P/-2B!#P&%2B!#O}%2B!#9U$g04aPS5c!%>&$2VhS5d!xP&W!s8$[CS5eg01hDS5fg04bmS5g!wN%O1S5hO2O4g01`VS5iQ!s@'S5jO4g04dH!s9-k!s9$ecS5lg04gCS5m!sD-n!z:%h_S5oQ5nO1O3S5pO4O2Q1_!uZ&!#Ns2j00Q!#Of9!$&O2!wI75!wI15!wI'!sP56!xo+1O2!sW+6!#h_$!wrL!wj%8!wjTQ!we%Q!w`+[O1Q!w@%Q5jO4Q5kO4Q!vK&!vC_!uk18!uk+3!uk-9!$tB$!$:$,p+01\!up-g03CiS5rQ5Yf;O1g00BBS5sQ4hQ4ef0!#46$!#3<%[O7!tP&:!$^-$hiS5tg04j<S5ug01_9S5vQ4h!y;%wO2Q13Q5tQ4gQ5w!$;W$!s4&t!s@$rg03EHS5x!s=$bf0!tE$!s%?g04kZS5y!s1$1clS5zO2!s\D!s%>n!w,'P0!s#bS5{!#Vr$T2S5|!#7+%^O1!xu&!s0$Jg04m:S5}Q5{O1g04nXS5~!s3$O5g03<7S60!w7,\O3!sd,!s7$g039BS61O7Q5x!u8$eQ!t;0!z5+!t>%O2!#>&$Q1JO5Q!t&'Q5d!xv&J!$<R$!t20Q61O7O3i2k1!%09$k!#@O%61O2S6!#C$%Q6!s7$3S6!$P?%!u#%!sD&!s3$!u9+!sd$!t3%_!#8-$3!s80!sB-3!#DL8aO4S64!s`'fEQ64O3S65eQ65!#DL/LO2S66!#DL-66O1S67!#DL$68!#DL866Q67!u]'7!#DL0GO4Q68!#DL1p+01@O2S69Q69!#DO-69O1S6:Q6:O3S6;!#DOB69Q6:!tG':O2S6<!s:&6<O<fPO4Q6;!#DO+NO2S6=O!#D,,6=!#DO/p+01BO2S6!$S:/6>!#DR6fO!x?$?!#Cf+f!#Cf'!x3'd!yB&d!yB&fD!si0h!#DN0i!#DN3!u#$@Q1ofN!t$2h!t$&h!#Ea$6AO3fI!s\&P!s{$fQ!#nb+!#Y%=!$O[Cg03X_S6!#7G$\Q1YO3S6C!#m&'!#OC>S6!$UD$!z4$0Q5df0!t}&EO!#Nl$3S6!#k5%lO1!#D[~!#D[8!vl'^!vl&^!tm&G!}-,!s6$H!z`'!~i$3S6I!#7i$2LS6JQ4u!w`%!s1$Q4uO3S6KQ6KQ6I!t1,c!t1&c!xy&g03CKS6Lg03:[S6MQ!#4i-dO3S6NQ6N!s<+g03FgS6O!yd,S6P!$m#%1Q6Mi2l6o_left!vv$lQ6M!s?%!s5%!w&%eO1i2m1f!vU$m!t&+O2S6QQ6Q!|W'!sZ&Q6QO2O6!t1+Q6Q!tL%6Pf0O6O6!wj%!wP00!x4&!s08!vB$!u_1^O3!#6V+6GO3O3Q!w4+5~Q4hO1S6R!w<&S!sB-}!sB&T!sB&UQ6H!w7$!#5W6eO4S6V!#5W'IQ6VO3S6WeQ6W!#5W/PO2S6X!#5W/XO1S6Y!#5W%Z!#5W9XQ6Y!v]'Y!#5W0KO4Q6Z!#5W5DO2S6[Q6[!#5W/[O1S6\Q6\O3S6]!#5WC[Q6\!tG'\O2S6^!s:&6^O<fTO4Q6]!#5W+RO2S6_!#52/_!#5W3FO2S6`!sK0`!#5W6j!#4l0j!#5T/!s;-!#<C'j!#<C%O3fH!sp0l!sp1m!#gy&6a!#5a+R!#5'$R!t25n!t2/n!t2,M!s`&T!s`%U!sz&bQ6DQ6!#[m'22O1!#4%~!#4%>!u&&d!u7/d!u7+Q1aQ6J!#@+%e!#>8&!s8/!sB-3!sB0f!sB+f!sB'!t<+g!t</g!t<,6IQ6UQ6SQ6Lg02RVS6c!#AS+k!#?M'!s0$JQ6TQ6RO5S6d!sK16O!sN0O2S6e!#A{%6RO5!sS2e!#B>,S6f!#3q&ci2n7br_bitspB112nQ6c!s@%!s5%f0Q6RO!$;8$m!tt@O4S6g!tD9O4S6hQ6L!t#/Q!sS96!|W$h!tn&!sV-i2o7br_hol!%X/$oS6i!sv1if0Q6T!tzEO3S6j!tJ6O3S6kQ6LQ6iQ6jQ6kQ6k!vF'ii2p7br_nex!#8E$pS6l!sO$l!#<X$!tDAO2S6!sB26eO2S6n!t>$lQ6m!s%$n!t>'li2q!ue$ave!t>$qS6o!sO$o!#eL'lO1O1S6p!tH6O1S6qQ6q!{?$oQ6q!#9U-l!s?$!v/+6ef3O6O6!sG,iQ6n!y`'H!sA0!w60kQ6TQ1Jf1!sd1cQ6hQ6RQ1J!#:Z$i2r2H!#NM$r!~U/!#:lL!#;$;!|E-a!w5+a!|E0!sH1!}D+!sK%O!#K<-!~e%4aQ4e!~^%!s1$Q4eO3S6rQ4w!s:$b!#NM$O3S6sQ6sQ6r!tX3f!tX+f!tX:f!tX/f!tX9!#=V3e!#=V-!#@o$e!#3W%!#3}1hO!s0-!sB'p+01g!s'$O3Q63Q6LQ5r!#NZ+6d!t;0iO3S6t!y;,!s:$Q!#O506f!#?6,O!sH%!t^%S6u!sa7S6vQ6v!y=&5ri2s5q_re!|^%sQ5r!s>%!s5%f0Q61!|d,!tv/!tf3O6S6w!tf1u!sI6x!#4/%!t0'Q6wQ6xQ6x!{B,!sA'i2t5q_ou!ti%tS6y!s_1y!#Ck$j!tnDO5S6z!ti<O5S6{!~_$yQ6zQ6{Q6{!|T'yi2u4q_in!tB$uS6|!sL$|Q!~N,!tB0O4S6}!t82O4S6~!t-$|Q!sC3tO4Q6~Q2!y~%|i2v4q_o!$hN$vS70Q6|Q70f0!y,0jO3!ui7O3S71!t,/O3S72Q6LQ70Q71!s%$2!t9$cQ70i2w4q_b!vk%wS73!sL$3f0!|/,l!{$+l!|Q0!tK4O2S74Q74Q1aQ73Q74!#5>&!t8$Q74!v;$ff4!#4Q+!ue$Q72Q6tQ6u!#5Q2yQ6~!#5r,!s0-!#Ur,kO1O2!#5n2!y4,{!z1$!{^%!#Vp'i!sX25r!z;$!#WE$!sA$i2x2H5!uW$xi2y2H!#A[$y!#68r!#6L:!~m/!wP+]!u{+]!#4{0!y,/[!#Z9']!|~%[Q!#[@9]!#5P-]!#5P4!#582[!#C#'!t,5O3eQ5wf0O6!u:35tQ4bQ5uQ5vg0506!#n45\!uD%!s}%\!#n41Z!$&H175O1S76O1O1Q76!s%B5y!s+$zO2!sRE!s%=!#`}m77g051RQ75O1Q5|g052m!s3&@!s-$S78g054L!s;&}Q77O1Q5~!s-$!wZ%5V!sC$g055!sb'F!sb&9O3Q78Q79!xb;\!xb/\!xbEZ!xb1\!xb%Z!xb+!xU&Yf:O1Q!#g$&p!#a]%!x3-!sT%!$uc&f?O3S7:fu!%8#$!sh5Q7:!sf5Q1ag057OS7;g00A1S7<!#>Z$7;Q5af;O1Q7<O3Q3_g00LiS7=!#<x&7!&,n$7>!&7y&!%+B%1S7?O1S7@O3S7AO1S7BQ!s\+!sT&!$g8$:!#ot%7CO3S7DO1S7E!#Sz8_O4S7F!#Nj&fCQ7FO3S7GeS7HQ7G!#S}/JO2S7I!#S}-7IO1S7J!#S}$7K!#S}87IQ7J!tL&7J!#S}0EO4S7LQ7K!$$#2}O2S7MQ7!$$#/7MO1S7NQ7NO3S7!$$#C7MQ7!$$#&7NO2S7P!s:&7PO<fNO4S7QQ7OQ1G!#dp$7R!#RO%67O2S7S!s?$9O1S7T!s?':O2S7U!#Sk2dO1O2S7V!#R|+d!#R|&7WQ7BfBQ!#ba-g!sC+X!#SA+LO2S7YQ1ofL!sC&ZQ7BfGQ!#b9$O!s;&[!$#NBg02dZS7\!$#SUX!y_%O2S7]Q3T!s7'@O2S7^!$#1&6!$#1;7Ag02fES7_!$1f$!$#?~!$#?9!zs%!yh%!xJ%7RQ7SQ7TQ!w|%7VQ7WQ7E!wX%!wF%7YQ7ZQ7E!w2%!w$EQ!v{W!vp0CO2S7`!vpFDQ!vk~!vkB!$]T$!#3g'4ng058oS7aO3O1!s>2:KS7bO3O1!$&1%!sD'g05;jg05=I!#;[+3O1S7cQ!sn37cQ!si+g05>iS7dQ7<O1eQ!s/&g05@AQ4efB!#6i+]O5Q1jQ4aQ4a!so$4Q5r!sQ$AZS7eQ2FQ7<!#7O+!#7y'CO3S7f!#7\/^!#7\$AQ5r!sW$fg00I:S7!$SL$hQ4IQ1JO5S7hf0Q7f!#6m%7?!#6h$i!so12O3i2z2z!#k&$zO2!tt7Q!to>DO3S7j!to0_!to1!tV%jQ!tI/_!tI%!tC%!#~FQ@O!#~FccO!#~Fx!vTLFO3S7k!vT0a!vT7k!vT0a!vT%!sE&!%4t+fGO3!sO0bO7Q5rg05C!%N#'DQ26O1S7lQ7iO3Q4`!vV,!sl'IO3S7m!wI0!s_%!sG'J!{z%nQ!&7f$!uq&!#wR&1DQ7mO1S7o!$kC$fp+01@!%_j%1Q7!#u/,!tO&1Q32Q7lQ1DfJ!#bp$!#r=+32Q7iQ1DfKO1!yA+f!#>[8hO4S7p!#>['LQ7pO3S7qeQ7q!#>X/SO2S7r!#>X/rO1S7s!#>X%t!#>X9rQ7!$}v&7s!#>X0NO4Q7t!#kW5GO2S7uQ7u!#>X/uO1S7vQ7vO3S7w!#>XCuQ7v!tG'vO2S7x!s:&7xO<fWO4Q7w!#kW+UO2S7yO!#k2,7yO1S7!~5$!#kZ,IO2S7!%#g/7{O1S7|O!#k]3m!w^$6!{>%!wv-P!s>$!wk+!s5$O3fK!sc0o!#?U$!$i:+20!#?8'~!#?8+UO2Q6b!t03T!t01T!t0&P!s[&WO2S80Q1ofX!sx%8!$I'$1Q!%M^+!$Lxc\!#;R,iO2S82!$~,O!%M>+UO3Q!%Lp'82!s7$S8!%Lc&!$K]P!|/&!}}$!vR'!$~G%!vL$f2O2S84!%KV6f0Q1DfXO1Q7lf?!$U=&!#A-~!#A-2ng00gU!#3S$2!~z,n!xW,!~h$O!$,R9iO4S85!~H+MQ85O3S86eQ86!~H0TO2S87!~H/87O1S88!~H%89!~H987Q88!tI&88!~H1OO4Q89!~H6HO2S8:Q8:!~H/8:O1S8;Q8;O3S8<!~HC8:Q8;!tG';O2S8=!s:&8=O<fXO4Q8<!~H,VO2S8!$,,/8>O1S8?!~H2JO2S8@!sN0@O1S8AO2Q3CQ3DQ1kQ!}W-1o!}W'8B!sZ&3WO2!#uT&!}|&!$jO$8C!~6,2!s]+!sx$!}O%W!s9&E!tL,2cO1O2f!#L-%fYO2S8FQ1ofZ!sR&G!%#j'2yf9!%#[+!z`r!%$OB!ud'!#9t$S8HeQ8HQ3_Q1kQ5S!sE'!&cO'<!#Q~%8IO!}3$JQ1k!sQ'oQ1Jg02=TS8K!sY$!$oK$O2!sQ%L!#6p+5d!#<\/LO3S8MO1S8N!#4+%OO2S8P!y[$!$Jw't!sW,MO3S8Qf0O2S8!#{#$Q8R!%%D&B112aS8SO2S8TO!$iM9jO4S8U!|m+NQ8UO3S8VeS8WQ8V!|p&7y!|f+7z!|^&X!#<$9yQ7!%ej&7z!|^1PO4S8YQ8X!|a,7{Q7{!|T+7|Q7|O3S8Z!#;nC{Q7|!t5'|O2S8[!s:&8[O<fYO4S8\Q8Z!|O,WO2S8]O1S8^!|&-]!x\%_!|R0KO2S8`O1S8a!sQ-`!sQ%b!|O&8BQ8JfMQ8CQ!{i+8EQ8JfRQ8FQ8G!$S=Z5!$S@HXQ11Q!z=$!$RhC8J!#RO~!#RO93_Q8LQ8TQ!y_%!xf%!wZ%8^Q8_Q8aQ!vk/!|K-!|C'!|>%c!w'6c!w'~!w''!$Vm+!t\'S8d!w3Fc!w3~!w3?PQ8S!w3L!#4,6RO3S8eO!#A0$O2!w=5!s\8V!#S3$!sY%!w\+!$iC7~Q3L!$i;<!%C~-43!%iV2!s2'!$i_fRO!%,th!#Cf/R!%iHR!tZ$!$@f'82O3S8f!#DN'!$i/S3Q11f1Q84O!$w]&5df2!#9>%g!$rc6!#DP-ZO!#O_0ZO3O1f>f?!%Cj&!{3~!{3311Q4xQ8Q!$RW1!#V1,u!t0$:p+01LQ8Qp+01DO6!%~0'aO4!%o]$k!#;}'g03L]S8hQ5fQ5xQ7hf6!#l;$Q8MO1Q8OQ7iQ!#l&9g!#l&&8N!s5%61O7O1S8iO1S8jO2Q1CQ8j!#73$2!tD11j\Q!sN%k!#=6%kQ!#>T,8jO!&Bn+!w{%e!sV$O!#Ry$!sn+2Yf!u1,7!u1'Q!#X1&!s1$S8l!x]$!uA86AO3Q8lp+01h!$$G$8mO1S8n!#>|$o!tl&o!#>|/!tk%eg05DUS8pQ5ff4!#A,$qeQ8qQ3_Q!s<%5!s<%r!u>-oQ5m!s>'sO2S8t!uE-5F2S8u!sH-vO2S8w!sH$3!#`+$GPS8xf5O1Q32Q8sQ!sI%yO3S8z!sp&!sF&1FO2S8{!sc/HmS8|g023YS8}Q5i!t5'~O1S90Q1JO3S9!v~$!#aF,JLS92g05KjS93!s[+O1S94!sX$O1S95!t4/MGS96!tQ%!sw$7!sC/NdS98Q5v!tL,99!sP+:Q1kg05PBS9;!v^,9<Q1CQ32Q5e!s;+g00MBS9=Q!zz$!s:%Q3h!yK$3uO2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2f0!wy$tQ9F!#D=8kO4S9G!#D='OQ9GO3S9HeS9IQ9H!#D=%8>!#D='8?!#D=$9J!#Mu9>Q8?!#LT&?!#D=0QO4S9KQ9J!#D=+8@Q8!%M:+8AQ8AO3S9L!#McC@Q8!%M2&8!ux$M!s:&9MO<fZO4S9NQ9L!#D=+XO2S9OO1S9P!#Cj+9OO1O2S9Q!#D=/LO2S9RO1S9S!sQ-R!sQ%!%;H220!s>%UQ7~Q5SfN!sC0!%/l$9!#qE+23!#M^&9W!sp+!tk%XQ81Q5Sf!tC&fZO2S9YQ1of[!sX&Z!#A4C5U!$p,<S!$p,~!$p,:!~z,Q8mO1S9[O1S9\O2eQ8te!z\$wQ9EQ!z,%!y4%!x$%9PQ9QQ9SQ!w9%!w#%!#;/&p+01nQ1JO2S9]O2fNQ9VQ!vp%!vf%!sO-22!sO&^O2fSQ9YQ9Z!#<6%!%G0,!#\7D!%%\D!%$8,!#>IFC!#>;\Cf2!$j>$!#>7+!#Q#$!%$4B29O1p+026f6!z^%4!y&~!y&?8uQ!xz%_!xz$w!xz%zQ9D!xzL3!}f&nQ32Q1JQ9]O2O3!xz6!sO&22!sO'^!sO$!xz/!$]H^!#a<&YQ6C!#DC,!$]@?9`!#53%!#j%&1JQ6E!#i}$1!sG$af0!wo$!$4L%!$P;~!$P;88x!}i$Q32Q9\Q9_O2O3eQ8z!wp%{Q9Cp+01cQ3_Q91Q9BQ6H!s2$5Q9A!x2K!$,A/:!#;u'bO1S9c!x859c!w{,!#{`u8dQ3T!%$2+!#{U=9b!#{U~!#{UA!vT,92Q93Q5i!wo$O1!v^&O1eQ95!wm$97Q9@!w_':Q9?!s2'<Q9>g05QX!#?K%Q6HO2!#7+M32!#O~2SO3S9d!#P%%Q1J!#@>%!#7A7!sd5W!#Pd'S9e!sd-!#7V<4!#lge!%kc5!%BO9!#l~O8fQ1YO3!%l8/!#83R!~x%f1O3Q4:!vR&8g!v8,!#87C8O!#OH0[!#FO$ffAfZ!#8DE!%9Ms!#Fg&8nO1Q!#F^$!s1$!#FZ,eQ9>e!#O2$!s$1g05S8S9gf5!{B$g!zp&Q6I!$e\/7l!#FH&Q7iQ7lO3S9h!#Fw8oO4S9i!#Fw'SQ9iO3S9jeQ9j!#m}/ZO2S9k!#m}-9kO1S9l!#G-%m!#G-89kQ9l!tI&9l!#G-0UO4Q9m!#m}5NO2S9nQ9n!#m}-9nO1S9oQ9oO3S9p!#G@B9nQ9o!tG'oO2S9q!s:&9qO<f^O4Q9p!#G=+\O2S9!&#D/9rO!$ex2PO2S9s!sK0sO!$ex424O!$e--24!$ex09eQ1DfWO1O3!#m5&!sO&6!s^17O!$tF2\!sE$f\!su/5dQ9f!#3s%!'&I$3fW!sV&^!sV%_!sV&!#y'w8!#[EP8f!&EgO!~k7!#xK%!#v;%!u{&f!#64$!&E48!#[2$_!~h2_O3O1fD!#xk~!#xk9!x$+!t]/Q!#8I'Q!':U%!$hY+Q8eO1S9tO!$hZ&9tQ9tO!$hL+Q9dO1S9uQ9!$&d+!t-2T!t-0T!t-$9hQ6I!s%$L!$]M'!sX,XO3S9vO1S9w!$h/$Q9v!#:<'x!#Ye-5|Q9w!#|`+!s>'S9yQ9y!$aB'!wS$!$gz5!$d`09wQ!t''O4S9z!t'6O4S9{!$gi29zQ9{Q9{Q23Q!$g46!t49O3S9|!t13O3S9}!$f{%!sD4iO3Q9}!t4$!$fs+7i!t'4O2S9~!sb0O2S:0!$fb%9~Q9~Q:0!sn$!$fK+!w,%!wH+Y!#h3+!t,0O1S:1Q:1!y7$oQ:1!$fQ0:1Q9x!tC&!$fN4:0!#8e$f2!$fM;9}!x1%!$fq26cQ9{!sA0!td$!$fIu!#a&&8!zS3NO3S:2O1S:3!{H&!s4%4!#a:<!#S-$!$bo&Q:4p!$be'O1Q5|Q:3Q!'H&$!zz/:5!$Po%!t]$f6O1Q:5O3S:6eQ:6Q4`!|@6O!wv$1DfO!sr0!{Y$!#l`$bO1g05TQS:!&@@%@fP!$8o'6g05Uf!so$Q1JO3Q5ff7O1!&vT-bO1Q:7!s?&O1S:8Q2@fO!$8x'!sI&!s}%!s5+1!&Bk%f0Q5lQ5m!&};$!#c4&9!sp%9O3S::O!&C#@o!uc$bfYQ2@fRO1O!&C6%!u6$:S:;!tT05Q1bQ2@p+01K!td%!#5-$:!$+0$!t,&!ta%8!ta/8!ta%<O3S:=!#;2%!t['!&%Q$Q:=!&P|/!s>+!s6+!&EW'!tT-M!tT%SO1O3f0!ubA2!&v2$bfZ!sY+S:>!ue/g05WD!t$&L!t$%R!tX,!vM$fYg05XmfRO1fUO7Q::!$];,2!&y'%!v>$!#8O$g05ZE!s6'!$2V%!&Gn'P!um%!whAn!u+&X!w5+O4O2S:?O3e!yQ&!v|&@!&s?'!t/$:@!t'%:?O3g05[ag05]=f0Q7<f:!v-%:>f@f4Q1aQ5tQ7gO2!%rS$iO9Q1jQ!&dB%jQ5rQ5r!#g;&!$Cj'f1Q7<f<!$CB&f0O2S:AO!'2m-!{D,!%HB$:!&{:$bf\Q2@fU!uC$!'3E1!yT&0!yT/!sc&CO3S:!#b^%!s\$!#k{$!sD&E!#C=+:CO2S:F!s7,!#kj$!sO&GO2S:H!tD'1Q32Q:CQ!s=%IQ32!tC&<!sT%!sc'!s5&KO2S:L!u'+5t!$bi$Q5i!t,'MO1S:NQ7gO3S:OQ!$N`-98Q:MO!#R+&S:P!tS,96!ui$96!t7$!v2+1g05^XS:Q!sD$:Q!sD2Q8x!s?$8x!s]41][S:R!t>$S:SQ:R!tt&!u>&TO1S:U!t71`4S:V!sX&WQ:VQ!sL%X!sL1aSS:YQ!#nM$!ui&ZO1S:[Q!s=+!t2&\O1S:]!t}0|Q!sS%^!s1$!sG$_!sG/!#UP&f!%OU&:`!s:,!$3s&:a!sY%!#n2$!tR&b!x\&!#n5'!s>$Q!#n0'!s5%!#n0-:c!uM-287S:d!us&eQ:d!us&f!#B]&g05c2S:g!sI&hQ:g!sI&i!'d=&!s$Ei2{2q!'Yl${O2i2|1k!s3$|O2!}#L=O3Q!|u7!|i']Q2@fV!|i8!|K%!s>&!|?%!|4%!{u/!{j/=!vz%j!{j&!s5&kO2S:!'g[%!{H%!{09=!zj1!{',=!{';!sX3!zv-!tJ&mO1S:n!sK0!zi%!s?$o!s?0!zP-!sd&pO1S:q!sK0!zH%!s?$r!s?0!z7-=!z7's!uk&!z'$!yV-Q!yI&!tS$!#I>%11Q!y<&!s<$u!y<M!y6'!y1%!$U{QPO!$U{b23!$U{y!{BE?!{BB_Q2@fX!{B>5!{BM!$[]$:v!{B&!'|6$2!{<E?!{<;?!{<;?!{<=!tS&w!sH2!{9%!s<3!{6-!s^&x!sH2!{3%!s<3!{0-!'~l&!{,A!tG&!{&/!s9$!zyE!s$%!{#'!x]>2Q7<f@!x]B`Q2@fY!x]>6!x]M@!vP%y!x]&!s5&zO2S:{!xcE@!xc;@!xc;@!xc=!tJ&|O1S:}!xf6!s?$~!xi;!sd%;0O1S;!xl6!s?%2!xo;!&q,$1S;3!xrB|O1S;4!xu3!s<$5!xxS!#4qQT!#4qd7!#4qy!{174Q7<fB!{1BbQ2@!#`\$!{1:8!{1MBO1O1!{-&B!#4eJB!{$;B!{$;B!{$=!tD$S;6!#4e6!s<4!zz-!s^&7!#4e6!s<4!zt-B!#4eF!tG'!zn-!s9%!zeE!s$%Q!xI45Q7<fCO!#LP&!w/+1!#LM2!#tT$!xY%cQ2@f\O!#LJ<1!#LJ-!}E&8O3p+029!sY%!#LG$!#uQ%!#L3&;8!#gb,!xm&!sd&9!u3,1Q32Q;8Q!s:$!yI+C!sN%:!s]&C!yL/!#L51!sy&;O1S;<Q7g!sK%!#L2-;;!#L2'Q!z$/1!z$%C!z$4!{L$Q!s?38x!s?$8x!sX4R!t1%!z,+!u4&!#DL2V!sM&VQ!sA4!z/'!uC&>O1S;?!s=,!sw&!#7c2|Q;>O!s-%!sA2!zH+!zF%!s7-C!zY/!#KX$!w~/!#KU'!s]&!#KU&!s5%!#KU,!u3-d!uN&d!uN+!s>%g!s>&g!s>&O!{:FO!%s3RX!#6{d;O!%s3~!}R'7Q7<fE!}R+3!}R<4O!}R,fQ2@f_!}R>4!}R/!$Ck$;A!}R%<!}R&qQ!}I,A!}I5!s[&B!}I3AQ!s:$!}I+F!te$!sZ%F!}F>!sv&CO1S;D!}F9C!}F94!}F%F!}F44!}F%F!}F44!}F%F!}F5C!}F/!t}$S;E!}F5C!}F&E!}F:!uC&FO1S;G!s=,!sw&H!}F5F!}F&H!}F:4!}F3F!}F54!}F74!}F14!}FAC!}F&E!}F2C!}F&E!}FO!zb65!zb-gQ!',m$!zb<!$H8$Q8s!zV%=!zV&r!s+$t!s+$!$Ja+Q8y!z2,G!z2-!s2$S;I!z5499O1S;J!z%/9:!yq25!yq%G!yq45!yq%G!yq45!yq%!sX3R!t=$!yq,!td&K!yq4!sM%VQ!sA4YQ8~O1S;L!ye,!sk&M!yJ20!y`$!s<34!yR,G!yR0<!s+$>!t9-d!tT&d!tT+!xw'!s>%g!s>&O!xuH!#7=O\!#7=d?!#7=}!{3'!'rZ$bfiQ!'4n$!#Fm6=p+02@!zs&p!#i6'!sM$!#f=$<!#6T4!#iY$;N!#6T1:<Q!s:$!{H+J!{H-!s2$!#6T9!sv&OO1S;P!#6T8O!#6T88!{a%J!{a48!{a%J!{a48!{a%!sX3R!t1%!{a+!t}$S;Q!{a4!sM%VQ!sA4!{V'!uC&RO1S;S!s=,!sw&T!t_2|Q;R!#6T%!sA2!{o+!sw$!#6T-JO!#6T3!w{/!#6T'!s;%!#6T'!s5%!#6T;O!|[&Q!|[1!s>%g!s>&O!|[H!yy1:p+02A!yy/9!yy29!yy5!#v5$;U!yy39Q!s:$!yy+K!yy-!s2$O2S;V!y|8!sy&WO1S;X!y|9W!y|99!y|%!#5C2Q!s?$:Q!s?38x!s?$8x!sX4R!t1%!y|+!u$$S;Y!y|5W!y|&Y!y|:!uC&ZO1S;!#O:,!sw&\!y|5Z!y|&\!y|:9!y|3K!y|59!y|79!y|19!y|AW!y|&Y!y|2W!y|&Y!y|I!#7WQ`!#7WdC!#7W~!#?7-!#O6$!{E&;!wI%!tO%!|P-<!|P2J!|P/:K!w<0L!|<,N!|<-!s2$!#773:TO1!|&8!s?$!|&6<!|&%N!|&4<!|&%N!|&4<!|&%!sX3U!{},!ti$S;]!sH2X!{x$!s<3]!{d,!s^&^!sH2_!{_$!s<3a!{Q,N!{Q5<!{Q7<!{Q1<!{Q>f!{L$]!{L/i!{G$]!{GK!xY'=!xY2j!xY0k!tD0l!xY,O!xY-O!xY9m!xY;m!xY9=!xY%O!xY4=!xY%O!xY4=!xY%!sX3n!xY,!ti$S;_!sH2o!xY$!s<3q!xY,!s^&`!sH2r!xY$!s<3s!xY,O!xY5=!xY7=!xY1=!xY>t!xY$_!xY/u!xY$_!xYG!#4xQd!#4xdG!#4xy!zm%?!zm2y!zm0z!vX0{!zm,R!zm-R!zm9|!zm;|!zm9@!zm%R!zm4@!zm%R!zm4@!zm%!sX3}!zm,!ti$S;a!sH2~!zm$!s<2;!#=E,!s^&b!sH22!zm$!s<33!zm,R!zm5@!zm7@!zm1@!zm=;4!zm$a!zm-;5!zm$a!zmI!x:'!w~%!'o#$;c!#CH4!s@&d!#CH1;cQ!s:$!xh+S!xh-S!xh8!wA%!sv&e!xt:!s?$!xt6A!xt%S!xt4A!xt%S!xt4A!xt%!sX3R!t1%!xy+!tz$S;f!sM2V!sM&VQ!sA4!x{'!u@&gO!s:-!st&h!t\2|Q!sM$8|Q!sA3!y9+!st$!#C?-S!yJ5A!yJ7A!yJ1A!yJ=:d!uK&d!uK+!s>%g!s>&g!s>&!yRC!#5AOh!#5AdK!#C;z!#bO$:!{\5D!x6%i!{\2!{Q%!sC$Q!sC$!s:+V!{e-V!{e>!t#&j!{e;j!{e9D!{e%V!{e4D!{e%V!{e4D!{e%V!{e5j!{e/!tz$S;k!{e5j!{e&k!{e:!u@&l!{e/!st&m!{e5l!{e&m!{e:D!{e3V!{e5D!{e7D!{e1D!{eAj!{e&k!{e2j!{e&k!{eG!yA1!+aS$;n!yA8!sC$Q!sC$!s:+W!yA-W!yA>!t#&o!yA;o!yA9E!yA%W!yA4E!yA%W!yA4E!yA%W!yA5o!yA/!tz$S;p!yA5o!yA&p!yA:!u@&q!yA/!st&r!yA5q!yA&r!yA:E!yA3W!yA5E!yA7E!yA1E!yAAo!yA&p!yA2o!yA&p!yAC!#5~Ql!#5~dO!#5~~Q;I!{I8H!{5-!s2$!{R/Z!sC-Z!{R>!s_$S;s!{R;s!{R9H!{R%Z!{R4H!{R%Z!{R4H!{R%Z!{R5s!{R/!tz$S;t!{R5s!{R&t!{R:!u@&u!{R/!st&v!{R5u!{R&v!{R:H!{R3Z!{R5H!{R7H!{R1H!{RAs!{R&t!{R2s!{R&t!{RE!y-4I!xi-I!y-3[!sC-[!y->!s_$S;w!y-;w!y-9I!y-%[!y-4I!y-%[!y-4I!y-%[!y-5w!y-/!tz$S;x!y-5w!y-&x!y-:!u@&y!y-/!st&z!y-5y!y-&z!y-:I!y-3[!y-5I!y-7I!y-1I!y-Aw!y-&x!y-2w!y-&x!y-A!#5XQp!#5XdS!#`m}1Q;V!{$,]!{$-]!{$>L!xR%{!{$;{!{$9L!{$%!#^+2Q!s?$:Q!s?38x!s?$8x!sX4R!t1%!{$+^!t^%|!{$5{!{$&|!{$:!u@&}!{$/!st&~!{$5}!{$&~!{$:L!{$3^!{$5L!{$7L!{$1L!{$A{!{$&|!{$2{!{$&|!{$C!x?4M!ui$<0!x?:!s?$!x?6M!x?%!#^J2Q!s?$:Q!s?38x!s?$8x!sX4R!t1%!x?+_!t^%1!x?4!sM%VQ!sA4!x''!u@&2!x?/!st&3!x?4!sM$8|Q!sA3!x-+M!x?3_!x?5M!x?7M!x?1M!x?@!uK%d!uK+!x?'!s>%g!s>&!x==!#4?Ot!#4?dW!#4?|!zS%;_!zG:!y4%P!x>%4!zS9P!zS%b!zS4P!zS%b!zS4P!zS%b!zS54!zS/b!tE%5!zS54!zS&5!zS:!u#&6!zS/!st&7!zS56!zS&7!zS:P!zS3b!zS5P!zS7P!zS1P!zSA4!zS&5!zS24!zS&5!zSA!x#7Q!uj%8!x#9Q!x#%c!x#4Q!x#%c!x#4Q!x#%c!x#58!x#/c!tE%9O1S<:!x&38!x&&9!x&:!u&&;!x&/!sw&<!x&5;!x&&<!x&:Q!x&3c!x&5Q!x&7Q!x&1Q!x&A8!x&&9!x&28!x&&9!x&=!#3UQx!#3Ud!'7Zz!#?y/f!z29T!z2%!#d=2Q!s?$:Q!s?38x!s?$8x!sX4!z&'T!y1%=!z>/f!s:%>!sY2VQ!sM%VQ!sA4!z#'!st&?!z;/!st&!$Jr4!sM$8|Q<!$Jr:T!z;3f!z;5T!z;7T!z;1T!z;A=!z;&>!z;2=!z;&>!z;?!wb-U!wb%g!wb4U!wb%g!wb4U!wb%g!wb:U!vX%A!wb/g!s:%B!wb5A!wb&BO1S<C!we8!sw&D!we/!sw&E!we5D!we&E!we:U!we3g!we5U!we7U!we1U!weAA!we&B!we2A!we&B!we;!~xR|!~xe_!#Lh~Q!#b/$Q96fi!yy4X!yy%j!yy4X!yy%j!yy:X!xl%F!yy/j!s:%G!yy5F!yy&!sA3!yb'!st&HO1S<I!s=,!sw&J!yy5H!yy&J!yy:X!yy3j!yy5X!yy7X!yy1X!yyAF!yy&G!yy2F!yy&G!yy=!wJ-Y!wJ%k!wJ4Y!wJ%k!wJ:Y!v=%K!wJ/!&z,$<L!wJ5K!wJ&L!wJ:!st&M!~B/!st&NO1S<O!wJ3M!wJ&N!wJ:Y!wJ3k!wJ5Y!wJ7Y!wJ1Y!wJAK!wJ&L!wJ2K!wJ&L!wJ9!~CQp!+lV$!~Fcc!~F~!yZ$[!ya%!#qz2xf\!ya%n!ya:\!xW%P!ya/n!s:%!$Ge4!sM%VQ<!$Ge:!st&R!ya/!st&!#~%2|Q<!$Gb%!sA3!yM+\!y^3n!y^5\!y^7\!y^1\!y^AP!y^&!$Gb1!s>%g!s>&O!~$>8xf]!w+%o!w+:]!uz%T!w+/o!s:%U!w+5T!w+&U!w+:!st&V!w+/!st&W!w+5V!w+&WO1S<X!w/8]!w/3o!w/5]!w/7]!w/1]!w/AT!w/&U!w/2T!w/&U!w/7!}eUE!}eeg!}e~!y?$_!yF%q!yF:`!x<%Y!yF/r!s:%Z!yF5Y!yF&Z!yF:!st&[!yF/!st&!$K24!sM$8|Q<!$K2:`!yC3r!yC5`!yC7`!yC1`!yCAY!yC&Z!yC2Y!yC&Z!yC9!vi4a!u_%]!vi/s!s:%^!vi5]!vi&^!vi:!st&_!vi/!st&`!vi5_!vi&`!vi:a!vi3!,>d$1S<!%<F/a!vl7a!vl1a!vlA]!vl&^!vl2]!vl&^!vl5!}/UI!}/ek!}/~1Q<:!xr,u!w/%!#^Q2V!sE&d!sE%cO!s:-v!s:%d!y2:!sY&e!y2/!sY&f!y25e!y2&f!y2:d!y23!sq$!|u1d!y/7d!y/1d!y/Ac!y/&d!y/2c!y/&d!y/7!vL4e!u]%g!vL/w!s:%h!vL:!sY&i!vL/!sY&j!vL5i!vL&j!vL:e!vL3w!vL5e!vL7e!vL1e!vLAg!vL&h!vL2g!vL&h!vL3!|SUM!|Seo!|S~1Q<C!xR,y!ww%!$8{:!'l$$<!$8{/!,EE$<!$8{4<!$8{%<!$8{:h!xR3z!xR5h!xR7h!xR1h!xR@!uO%!u0&nO!s:-!u0&o!xj2n!xj&o!xj5!v/4i!si%p!v//!,Ey$<q!v/5p!v/&q!v/:i!v/3{!v/5i!v/7i!v/1i!v/F!u0&r!v//!u0&s!v/2r!v/&s!v/1!{qUQ!{qd33!{q~1Q<O!x5,}!wB/!x2+!sB%l!wo&!s7+~!sS5!x3+l!xD3~!xD5l!xD7l!xD1l!xDF!'QR$<t!xD/!t=$S<u!xD2t!xD&u!xD3!ud4m!ud2p!,3&'!ug9m!ug2!sV4!uj%m!uj7m!uj1m!ujF!sJ$S<v!uj-!t@+S<wO1S<x!up0v!up&!%HG/!{4UU!{4e7!{4~1Q<X!wy0B!wy>p!wy6!%6}5p!wy7p!wy1p!wyF!-C|$<y!wy2!%92$<zO1S<{!wy0y!wy&!sA$|!w|/!uA4q!uA6D!uA5q!uA7q!uA1q!uAF!sJ$S<}!uA2!$Mm$<~!}'2}!u>&~!z9,!z7UY!z7e;!z7~1Q<a!wD0!%3>5t!wD7t!wD1t!wDF!sJ$S=0!wD2!%-d$=1!wD1!sM%gQ!s>%!yW,!ta%u!ta7u!ta1u!ta@<b!tU2!$Ds$=2!xs2b!tU&2!tU'!xqU]!xqe!%-rz!vl%w!vl7x!vl1x!xOF!sJ$S=3!vx2!$|H$=4!xO23!vx&4!vx,!tP1y!tP1y!x>Ak!tD2!$<%$=!$,52k!tD&!$,5%!x<Ua!x<e!${W{!v[-{!v[1{!x,F!,c}$=6!vg2!$s6$=7!x,26!vg&7!vg'!sv4!,bC$=8!sv2!$3t$=!$+j1!sM%gQ!s>'!w]Se!w]eG!#6f~Q<x!u|0!$n],!uy'!sB+!$hf&!s:/!$hi+!%~Z,5lQ5mp!#>m$!$mo'!s6&O1S=:O3S=;!v`01!sK,!#=X$=<Q!'<|/B!'<H%=:!vE$!sY$=<!&jk'!'<0&=:O2Q1DQ=;O1g05dQ!tX-=:fmO3O6p+03I!'VL&!sy&!w0$IO1O3g05ej!tV$p+025p+0!&=y&3JO1!tT&!#[x&p!,9c%1S==O1!th+f0Q7C!th27CO2Q:RQ<zO1fNO6!sp'VQ!sa33h!sa+3kQ:V!sY%JO6fbf^frf:!sa&8x!tM&!sc02!vh,!#?#$=>!$Kb$p!,Z6,!t-'!'@<'!sZ+!$%}$!sW+!$&|$2S=?!w=,!tF%V!,@k$!uZ0!&F,03JO4S=@O!&A2%!vh%=@O3S=AeQ=A!&F0-p+026O2S=B!&F3-=BO1S=CQ3hO2S=D!&F38=BQ=C!xm'C!&F3/p+021O4Q=D!&F642iO2S=EQ=E!{S+1KQ=EO1S=FQ=FO3S=G!&F6B=EQ=!&hs&=FO2S=H!s:&=H!tM%:O4Q=G!&F9'p+028O2S=!-kE$Q!&Eo$=IO1S=JO!&F?/2kO2S=K!sN0KO1S=LO2g02`aS=M!#6E$p!#>f+N!vJ$!sX&=N!s1+!v`%O!s4&!#6~&p+01!%?m$=P!sI&Q!&Nc0g00LHS=R!sV,!$Wd$=S!t7%!$8|'3hQ1JO3S=TO1S=U!|i'PQ32g00=9S=VQ3hQ=QO2g00<<S=WQ!tC&O!&D4'g00M_S=X!s@'!'&G%!th%Y!#<w%1JQ=W!t^,!#=]%Z!sL&[!s\%=[!t%&!t#+NFS=\Q!sN&!yQ$!+=l%=!+O0$!s7$!t#/!#=@%^!t#&_!vj%=_Q!&c:-g00NmS=`Q!sN&Q=!&D^&!w&/!$Mu$=a!tJ&J!uf-OSS=bQ!sA'!sd+!tW/!%4s$=c!tW&dQ=c!sg'Q9=Q!s?+e!s_3!#;i%f!sF&g!{-$!vb'!#5%$WO!&L3-3WO!+B;13UQ!&`u$5d!s4%!'80%3!}g$!sq0Y!#3/$h!st,Z!&mL&=i!tF+p+0!-Hb$o!s0$!t<2Y!t<0Y!t<0;!sg,BO2S=j!sj&!+tf$Q9`Q!&b\%3]!&b\&i2}2H7pB012}i2~2H!&A7$~!&JOAx!s+$y!sL=i302!,h3$30i311q!s1$!tC%!,CL$!-q#$U!s+$!,Pk$Wi327__sat33!sU$!'>B$!&cVE5xQ7hp+01W!&@O1p+01mO3S=k!#>n&Q=kO1S=l!&B<A3G!vx%3Q=l!s5%61O7S=!&dg%5oQ5mQ=mO1S=n!#8\$=n!#9-$e!#8R/UO1Q=?O3eQ32Q=<!#9,+!%i8%ffO6!sQ&CO1fRO6fzp+02!'|q$p+01i!#;M&dQ==O1S=oQ!#9^'28f0!#9C$!#?8+D!#?8$=>O3O4!sq$!#:j/!#?8$p+03J!#?E128!#@v/!$z=$=pO1S=q!t3%f0!sx1!+La&=oO2S=r!sn&4IQ=oO3S=sQ20!s7&!u$6p+03L!sv%1!#;k44I!sL,KO4S=!&P9%11Q=t!tR&eQ=q!&?c,!ux+!%b+$Q=<O3fvO6Q<{f2!#?4'!v]:!,E6'!#=H+S=uQ=rQ!u=/=ug05gD!uH$!#=e6!tx$v!}e-20Q=vO3S=weS=xQ=w!#=h27O2S=y!#=h/yO1S=!'B<%={!#=h9yQ=!'B<&=z!#=h32O4S=|Q={!#=k5jO2S=}Q=}!#=k/}O1S=~Q=~O3S>0!#=kC}Q=~!tM'~O2S>1!s:&>1!tP%;O4S>2Q>0!#=n/9O2S>3O1S>4!#=I+>3O1O2S>5!#=q/lO2S>6O1S>7!sQ-6!sQ%8Q=MQ!#<O%S>9!#;:&SO2Q!#=X-!#;9&>!,%21S>;Q=R!#<1&S><Q!#<}+Z!}_$VQ3hQ>:O2Q=[!#<k+S>=Q=X!s},>Q!#<a/_!#<G%_!#<G/S>?Q=\!#;D&S>@Q!#<=1!#:x%S>A!#<-$>A!#<-/S>BQ=`!sL,C!#;I,e!#;p,S>DQ=b!#;2'>E!sN-gQ=f!sN,F!v:$!#;:%>GQ!#;Z1!#OM$>H!sF&!}s%!#;Z0!&UR$>J!#:g+!,1;'>KQ!'CH-4!,I\$>L!{S$!sk0!,1:$>M!sk,!,1:'>N!#;T/AO2S>O!#:k%!+tS$S>PQ!s{%<!sN,CO2S>Q!sN&!+tb$S>R!'DI~\Q!,Cy'!'D9=>L!&sS/}!#<Q71!#<QG!&k_13!s+%!#<FAp!#<;EO2!#6L0!#63/:g!#9r$>S!#6;'g009BS>T!-%\$=>O!,F5&!x8$K!#QL'!#MX&!#P-+!#6}'!sc$!t&$pO1S>U!&Qv$!sk9!#3r$>S!#8T'1JQ>S!#S[%!s4$!s}1f!&p=%3L!#CE$!s|,L!s|-!#79$!#6$$!#4\$>4Q>5Q>7Q>8Q>9Q>;Q><Q>=Q>>Q>?Q>@Q>BQ>CQ>DQ>EQ>FQ!|M%!|3+>JQ>!#6$%!#Cz+!#C8%!#D2,!#C5$7Q>MQ!{Q%>OQ>P!s^0]!s^2]!s^,<Q>QQ>R!sR$!'$nh1\!'$nI!w++!'$k&f!-<S%!,8[-!,UA$p!{WC!#E&Sp!{Wp!w40K!w42K!$zA%!yt&!yO'!y{/f0!yl/M!{W4=W!s^,g02^A!+-|&:O!wZ$7Q1qO1S>VO2S>WO!'oi/!sz4g00K4!tV->WQ!,x70!{N'o!sK0O!'[483LO4S>X!#@6-1Q>XO3S>YeS>ZQ>Y!#@6%=!+/s+=!#Pt%>[!#?y9IQ=!+/k&=J!#?y33O4S>\Q>[!#?y+=KQ=!-0Q&1Q=LQ=LO3S>!+\[C=KQ=L!t8'LO2S>^!s:&>^!t;%<O4S>_Q>]!#?d/:O2S>`O1S>!'Zm,>!'Zm$>b!#?d/mO2S>cO1S>d!sQ-c!sQ%eQ=M!#>{+!/>s%Q=P!#?d2!#>0&!'N31S>hQ=R!#?++i!#?d,^!#?d,gO2Q=_!#?d-jQ=X!s},k!#?d/!#>|$oQ>A!#?d1lQ=\!#>|+m!#?d0d!#?Y$=d!#?Y1nQ=`!#?1+o!#?1+>G!#?Y/pQ=b!#?1+q!sN-IQ>H!sN,rQ9=Q!#?9'sQ!#?Y1!$n4+S>t!xg$kQ!#S,-!,4g&S>uQ>Mp+028!{c0[!w_%v!sX,!,4R&S>w!ss$!#Ri&B!s<&x!sf0^O1O2p+02=!#?3+DO2S>y!s]&E!s]&z!,|I03!&c%$3YO2!#5E~!#5Eg!~5%!}9%!|&%>aQ>bQ>dQ>eQ>fQ>hQ>iQ>jQ>kQ>lQ>mQ>nQ>oQ>pQ>qQ>rQ!w~%!wg/>uQ=i!wU%>vQ!w1+>x!wO,^!wO&!v|%>yQ>zQ1!,LlV4!,Ll+4^!,L+Gof0!#Y3%of!tS&!}='!#:L-b!-u4$pB!#C#~!#C#e4O3Q>T!#9K-3N[Q>VO1O2g03O9!#8I-V!x^{!#3t%VO2S>{!xi8!s=%!xZ+!#HKA!'iYK>VO2!#@2AQ>{!#H7E!}?~!}?GO3O6!#?R/LO!,:w%!sj%Q>U!s3-=<f0O6Q<|f1O6OBQ!&dS<g00>0S>|O1g05h_S>}f1Q7<p+01!&>c%>|g02Q5S>~f!'QS$?0O!$3m-!&MA$4pO3S?!#OY$3Q5tQ:Ng05j?S?2O3S?!#uM'!%|0+!t1%!#u<%O2O2O2i333q''pB0133!&Rd%EO2!u5>Q>|O1Q!u'-FO3Q!to'!t]%!tJ;F!tJ1!tC1!#z/TkO!#z/cM!#z/y!vWHH!vWLH!vW9!t2>2!t2&I!t2LI!t27!w[Uo!w[eQ!w[z!vF74!vF&K!vFLK!vF1!sy55!sy&L!~''Q>~!,G;$!}{21!}{&!}x,;<Q?2!#H7'!&On,p!-DH'!$5:Z23!w_eU!$'E}!v^,7!v^&N!v^/3!v^64!v^5D!v^0G!v^0O!v^1!so-5!so5J!so0L!so0P!so,!wMU7!wMeYO!%%K~96f7!v-5P!v-0S!v-0S!v-/!sX+X!sX0!|R1!%3N%O!#3fT2;!v^e]!v^}!%M%-!&4M$1!u}/!&1F,p!-BB%!u}%!,|U$!&V/%p+01\!{k&jO!&VI+1!s1+f0Q1AQ5rp+01Y!$/&'9!vy$Q7eQ2bQ2Fp!,Ch%!+Kd6p+02BO3Q!+Kd,3\O7S?4O3S?5g05k]!si'Q7<Q?4p!#u=&kO6!$35%!te&?5!t[,XO2O3g05m5!tR,]O2S?6!tU<C!tU2]O7S?7!uP$fBQ>~f>O1f0f:O8Q!#3-/Q2bQ?6fB!uX%?7!#34->!#_j+!ty+!,N8$p!&J}%1AQ5]p!#Vj$O!+?p$bg02=7S?8Q?8Q5Zp+02@O1Q5[!s0&O2g01i`S?9Q5\!s:&g01j>S?:Q4oQ5@!sY'1JO2!tP$2S?!-?|&bQ2:Q?;!xZ&bQ!t5/A!t5+!-o?$!t0+AO1Q!t'/A!t'0Q1b!uS/1b!s1'!y5&]g05nWS?<g0607Q5Y!xd%!sb&4Q>|!sb+>}g061ZS?=!sM-1Q5a!s2&!s<-3!s^-f0Q1_!sh%2<Q!+{A$!sA&g063:S?>!sj&D!,UW$!tf%Q?<f0f!v?&?!-#'%B00!-#a${12jQ??!t$+!s-&n0112a000510131!s'$2!s0$2j1012k00S?@!sT+!}d-0!s^$!-&@/!xo-=O2S?A!|Q&!zP$8Q2:!'@H'!v{'!vM2Q!vH+A!vH-A!vH+A!vHMQ!vC+C!vC&!v2o!v/=!uy,<!#dq&5r!xW,!ts$!uw@!#6T$!u0-!ugTE!ug~!ug?>O2S?B!xb&af0!#4H8G!#4H1aO7S?Cp+027!y3E?C!|N0?CO3Q!z]?Q?A!wJ%7;!vr,Q7;!zCD!u07I!u02cO7S?DO1S?Ef0Q?D!wpNf2!wh~!wh=?!#:t'af0!#;R$!w<G!v+8H!v+2bO7S?FO1Q7<Q?F!ztO7<!v'>S?G!#4eZH!y-?BO3!uT$E!t~$DO!#;K+1a!s1'!#6Z$!#;e/!v+;J!v+2dO7S?I!v+&IO3!-`5$!vz%!swHL!sw2fO7S?J!sw&J!sw'!w~:f1Q!ut@!y#+CO2S?K!#D`VJO!#D`cl!#D`vS?Li344HrunpB1134i355ELOOP!s5$5f1!wJMM!wJ2gO7S?M!wJ&M!#AQ&f0O2S?N!wU1!wR0!z{'!{1]O!wy,D!#D;$64[!u-<O!u-2iO7S?PO1Q2b!#Do+iO2fN!#Cm%Pf2Q>~fJO1f1f;!#DB$>|!s;+!#B=$!#D3$KO!v_NQ!tW2kO7S?Q!v_&QO3Q!vU3!u_/H!#Dr$!zWSO!zWd41!zWw!zL%!zC%!s:$g!vcJP!vc2jO7S?R!vc&RO!#Ho,!#}M&!vo-!#6n9L!#9s<!wF+!/,a$!sV%MO2!sq+O2S?SQ1aQ?S!#5w&?S!sN&NO2f0O3!tE-!sC-P!sC&!tm>f1!teDL!y,YS!y,e5!y,}i363ELV!s3$6f1!v[6SO2Q2B!s?%f1f0O4!#8N1!#Iy&1f!#_$%!vO'O!#E^$!sQ,!,|s$!#9+&5]Q5]f0f0Q?<f3f4O2S?T!u'%9!#9&,!t~$;!t5,!/7<$?U!t8/!xO%!,5Z$]Q?U!z|+!s6%T!~q'20!sk&4f5O2S?V!ta$!to-!wx$XO!,{3%!xZTZ!xZe<!xZwi375HrunG!xV$!$PE$j!uo5W!x=,V!#8;%66Q7<f!-J_'nO2fPfL!$9U&!#XK+2!0$]$1S?!#sG$3!$/w%J!tS&fS?X!s\6!&@5&?XQ6HQ?W!$In$IfK!#W<$!#`c%g067VS?Y!z\&!zV%XO2S?ZO3!#]q%3Q6MQ5mg0683S?[!sQ'ZO3O1Q5m!'N;%!#a_,!su2YO2S?\!su3Q!sp,\!sp'Y!#^$X[!y2e=O!#a`~!v/2[!}t$!v+;!sI$\O2!v3'!%Lm$20!#3>+]O2Q?S!t&2f0!sz&!tL$df1!#3a+;f:O4S?]f9!$i5'!t`,]!tY'!yY%4pQ!#4T1_!#4T-=!#4T4!wJ%`!#4^0>O2!#7zXb!x:eD!x:=S?^!#7}a7!#7v$pB01!$7\$!vF+^!vF/<Q4p!vG9_!vG-Q4pf=!vH&!#c_%]!sE2>!#\r&!s@%!vmLf1Q!uba0129!#_h%1c!s+$!tJ<!-`-%!-_^+!&t2%!#`p$Q:y!~}$!-_a2!t>56g02h@S?_!t7;!t/3?!t/&v!#4-$!sv+!sE&>O!$sP+f>!#gg$S?`Q1a!st2?`!wK$4Q4oQ4pQ4pO2g068PQ4pO1O6!uqBQ4oQ5c!wv&?O2S?a!#m,$2!u$4Q5gQ?!%Ti$?b!tj&?!'/z$!v?Be!|v,!$&&$0!#9d%36f;f0f:f6O8i383Hr!$a`$!/[#$[!sI$8!$+8'!/#U3i391a!sW$9!sz&+02Rf0fGO7i3:2Hr!s=$:f!'}U'!s6$4!tI%!{m%i3;2q!tx$3;!t8-12d!t8%12a12f!0W`$!t9$!$+9$d!sp-5f3f0f2f1O8i3<2Es!sN$<!sH/!uF$g!~I$1!#H3GK!#H31eO7S?c!#H3%cO3Q1_!sj$!#BS1_!};-p!$g^$!$Fu%!sH3!#BO-p-0f0Q7_g0692!#BI/!s#$!u3$;g069NQ?Kf0O6!sR$3N<Q?Lf0!$6j%!vz/5!sk'1!}X%a01!v`-!$0T$9!s2$4!s+3!$1+%7i3=2HC!s2$=i3>5HIall!s5$>i3?5Hws!,@9$3?i3@4Hmd!s4%@!yD=!u=$Wi3A5Hret!sU%A!sUEB2HL!sR$B!sREC2q!s~%C!sR7!#4a$!sR%!s+$E!$9c6!sL'212;i3D4Hput!un$Di3E5Htot!$1>$Ei3F4Hck!s4%F!tkEG5Hbud!sU%G!sU'1!sU<H4Hha!sT%H!$<%AWi3I4Hsn!sT%I!sTEJ4Hwh!sT%J!sTEK4Hws!sT%K!sTEL4Hfl!sT%L!sTEM4Hwr!sT%M!sTEN5Hou!wF&N!sUEO4Hi!v3&O!sTEP3H!tX&P!sSEQ3H!u[&Q!sSER3Hm!sS%R!sSES4Hsum!sT$S!sTET4Ho!tW&T!sTEU4Hop!sT%U!sTEV4Hwf!sT%V!sTEW2HS!sR$W!sREX4H!0JQ%3X!sTEY2HI!sR$Y!sRC!s+${!sL7!~Z4|!sL?!~Z%Z5Hsel!#5Z$Zi3[5Hdec1!s5$[i3\3EST!s3$\i3]3EBR!s3$]i3^7Hentry!sQ%^i3_4Hwf!s4%_i3`3HRn!s3$`i3a3HL!#7<$ai3b3HLE!s3$bi3c4HL1!$A]$ci3d2q!sg%di3e3HI!#5=$!0[]$z!uAEf4HCf!#7e$fi3g2E!uL%gi3h2E!t3%!+<M$!#>2$4!sx+0!w/>j!sL7!tF1i2H!v5%ii3j1A!s1$!-U1F4mQ4n!#=,$p!/&D&PO5!#EUGeg069jg06;Ng06<kQ1@O3Q4v!#Bj?wQ4n!/Vp%P!t@$O!/^41?deQ?d!shIQp!-z8$!#E+-!s_>!sT$!sa&!u`$TO!0Fl<!t;4Sp+01!0Yl&Q!#F~<!t5$V!s[&Up+01WO4S?e!t8-f1g06>L!sX$1!sM$g06>fS?!+-4'!s;$Q4!+S@&5Q?eQ2JO3!ul$!sI,VQ!sY$!#O|$?f!#O|%!tT$f0!tQ&Wp+01YO4Q2KO3i3k5flus!zC$3kS?gg06@E!sb$!sT$Vp+01Xf!,Ed9YO4S?h!#qS%1f=Q?hO3S?ieS?jQ?i!+Vh/DO2S?!+Vh/?kO1S?!+Vh%?!+Vh9?kQ?!+Vh&?!+Vh1?O4S?nQ?!+Vk2fwO2S?oQ?o!v^'!t=$oO1S?pQ?pO3S?q!$`,B?oQ?p!tG'pO2S?r!s:&?rO<fHO4S?sQ?q!+Vk+FO2S?tO1S?u!$_T+?t!$Kj$v!$`#'fyO2S?wO1S?x!sN-w!sN%yQ1!$tS/1^!s>%z!$W2'1!$W2&S?{!%6U+1JQ7@O3S?|O1S?}!-i1&!sY&!$aT$?~!sk,a!sk'@0!t@+!u8$@1Q1ofF!sC&2Q?}fA!sE&HO2S@3Q1ofI!sE&4!+hww1YQ3TQ!,i@F?|!+hw~!+hwK?f!,dT%eQ!{_%!zT%!y6%?uQ?vQ?xQ!xJ%?zQ!w~3CO3S@5O1S@6f<Q?~Q!wZ%@1Q@2Q@6fAQ@3Q!w2~TQ!,iZF@5!w2~!w2Qb!w2$f2O8p+01W!#Sc&!+Q#$!#5e-4n!#^c+nQ?gf2!sW6!#<7'002!te$!s3$O4i3l2HypB013l!#7O&!#<g/0!#<g+i3m4HFINpB213mi3n4HISZ!s4$ni3o5HCRCv!s5$oi3p3Hl!#?p$pi3q4Hle!s4%qi3r4R!#@m&ri3s3TRL!s3$si3t4!/b^&3ti3u5Hpadb!tl$ui3v3ED!#D5$v!ts7!w%'!#C_$w4rem!sa%w!wW7!#C;,N!s+$O!s+$P!s+$CfMf1f;f@f6f5O:!s:$[i3x6HbodyE!s|$x!tR?!#W]$2!t&1[!sXHC!tP&Df0f8O7!x1,!sD$Wi3y5Hdef!vC%y!u'-[!z\B!#B7$C!sLG3y!srHQ!vwB!sL%D!sL?!#CQ$z9Hgzstric!#Rm$zi3{3HBD!tZ${i3|3Heq!s3$|!xhC!s+$@!{'=!sF$<!s+$=!s+$>f@f0f8f4f3O9p!w44}!w4$'!te$}!sc/!tWH>!sLG3}!w4H?!vfE~3Hx!|u%~i406Hcap32pB0140i414Hcap!s4$1i422HF!s2$2i434Hdef!s4$3i442Hx!s2$4i453!sY'5!tx$!+I9$!zS%Bg06Adeo").
Qed.

(* fast-shadow: pure query elided (76.6s of the base lap; no proof-state or .vo effect): Set Printing Width 2000 *)
(* fast-shadow: pure query elided (76.6s of the base lap; no proof-state or .vo effect): Print Assumptions ZRepro_Pump_l1_raw_holds *)
(* fast-shadow: pure query elided (76.6s of the base lap; no proof-state or .vo effect): Print Assumptions ZRepro_Pump_default_zlib_holds *)
(* fast-shadow: pure query elided (76.6s of the base lap; no proof-state or .vo effect): Print Assumptions ZRepro_Pump_l9_gzip_holds *)

(* fast-shadow restore: importers of this file see the Zify default hook. *)
Ltac Zify.zify_pre_hook ::= idtac.
