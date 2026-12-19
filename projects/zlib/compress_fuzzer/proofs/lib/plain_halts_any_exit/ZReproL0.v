(** * ZReproL0 — config (0, 15): the stored-path emitter, computed exactly.

    model-rt lane (z-repro campaign), 2026-08-19.  Q2a of the (0,15)
    end-to-end closure: [zr_deflate 0 15 x] is characterised byte-exactly
    ([zr_deflate_l0_shape]), which is the compute half of
    [ZRepro.ZRepro_Emitter_l0_zlib] and the input to the inflate walk.

    SHAPE OF THE ARGUMENT.  At level 0 the dispatch is [deflate_stored],
    and with the harness's one-call-at-deflateBound shape its inner
    [dst_loop] runs with [left0 = strstart - block_start = 0] on every
    trip: the window bookkeeping happens only AFTER the loop (and touches
    only [d_ls]/[ts_matches], never the byte stream).  So each trip is
    exactly: 5-byte stored header through the bit writer
    ([tr_stored_block [] 0 last] + [patch_len4] + [flush_pending]), then
    the payload chunk direct-copied by [read_buf] — and the whole loop is
    an induction over 65535-byte chunks with the bit writer returning to
    empty at every boundary.  The adler thread is NOT re-proved here: the
    loop carries [GtAdlerLoop.AdlerTracksDone] and the trailer equation
    falls out of [adler_field_is_the_trailer]. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import GtAdlerChunk GtAdlerLoop.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproL0 () := KReplay.lz_vm "#$1#I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00I47Corelib7Numbers7BinNums1Z00!tLsTrees3TSt!t%t7Deflate3L!t'$!uL+4Init9Datatypes4lis!sF55Logic2eq!tet8ZBitsOut2BW00C!vmw5ts_bwC!u-z7bw_initC!wuy;ls_strstar!t1{=ls_block!t3%56Stdlib6ZArith6BinInt1Z2leK!{r?2!sD=8positive01!sKG!spH3C!za78eq_ind_r!{G=prod!{g?bool!}4}DSt00!w&<3ltb!sC<6shiftr!sc=add!{L{8bw_validK!vvA1K!vvA1!yY@1K!w<~!t'{5ZStrm!up?list01C!sF<andb!~:z4zmin!t&z:MAX_STORED!zR=su!uQs!#=8$4zlen!vq<3or!|V=3eqb!wS=neg!u$s4Base8Z_FINISH!t'w:Z_NO_FLUSH!}7B2!#9;zflush_pending!t3z7setD_ts!#>ew6set_bwK!#6@y2BW01!}@{patch_len4!#8Oz6bw_out!w@x?tr_stored!#?n$!u:~_buf!z[~D_ls!t,z?setL!#C--!#9#yd!u9}9!v@$strm!t/z8setZ!ze$!#8g;app!tKz6zs!|0v!t++d!vW~e8win_take!xh{ls_window!#9uz!xh$avail!wJ};zs!t1~!t1$!u>%tota!u>~;zs!t1,!|8<snd!#Lsy!#GX%0!{3{read!#87}6d_wrap!vX=fstC8!tIb8ZReproL0=z!#;c'hdrK!#RS62eq!#J}3!s@%6!#Rm$!#Zl73and!#QA=2l!#Ua<6ltb_ltI4!sF&9micromega:ZM!s1';!s[%!us$00K!sR56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!w/5!#HK,uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr02!stD3Op205!spE!#R^=!ur$!sF=6option!tZK3!vCF3!wn<8B!sJ&!sH6!z{-CZ!sT$Checker_sound!sXA=!sX0C!zS<4find!u`I!x-F4!#VtA!#OUr4Base2u8!~y<4lnot!tCw3u32!#6TlA!#Qe/_bw5!#8{y5d_cf!#Rnz8d_statu!#I#z;d_last!vJ$!wBm<!#Qd+_5!s}m>!#PT,w_!#Sqz4d!#V~t!yB+zs_!#`<{8dst_step!#>K75False!#;uG5!#?P73no!#Dz,5Lists7ListDef3ma!#N3r8Checksum9adler32_zK!#7E?!#?t/!#9`D5Psatz06!sOK2!#7-;3nat!sEC1!u2N!#8cE3!#D:;sym!#7`;8eqb_refl!sH<7eqb_neq!y;F7!{+z7zs_don!#Q^z:!#M0&!}=}zs_!zq$!#OB}d!ys&!#7Ym!#Mi&_all!xmF:!sJ<!#Fg$2!sjF2!#Az'4Bool!s'$<andb_false_r!#Ke@ge!sF=eqb_eq!#4]:5skipn!sd=to_na!#5C;6firstn!#3?J4!~,>3P!#v0C3!#Pwm!xR+part!#=-z0".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  The emitted bytes, as functions of the input.
   ========================================================================== *)

(** One stored-block header: BFINAL byte (BTYPE=00 gives the whole first
    byte after [bi_windup]'s pad), LEN little-endian, NLEN = ~LEN
    little-endian ([deflate.c:1674-1677] via [patch_len4]). *)
Definition zr_stored_hdr (last len : Z) : list Z :=
  [last; u8 len; u8 (Z.shiftr len 8);
   u8 (Z.lnot len); u8 (Z.shiftr (u32 (Z.lnot len)) 8)].

(** The stored-block serialization of the whole input: full 65535-byte
    blocks, then a final block carrying the remainder (possibly empty —
    the [x = []] stream is one empty final block). *)
Fixpoint zr_stored_body (fuel : nat) (x : list Z) : list Z :=
  match fuel with
  | O => []
  | S f =>
      if Z.leb (zlen x) 65535
      then zr_stored_hdr 1 (zlen x) ++ map u8 x
      else zr_stored_hdr 0 65535 ++ map u8 (firstn (Z.to_nat 65535) x)
           ++ zr_stored_body f (skipn (Z.to_nat 65535) x)
  end.

Definition zr_body_fuel (x : list Z) : nat := S (Z.to_nat (zlen x / 65535)).

Definition zr_nblocks (x : list Z) : Z :=
  if Z.eqb (zlen x) 0 then 1 else (zlen x - 1) / 65535 + 1.

(* ==========================================================================
   2.  zlen plumbing.
   ========================================================================== *)

Lemma zlen_nonneg : forall (x : list Z), 0 <= zlen x.
Proof. intro x. unfold zlen. lia. Qed.

Lemma zlen_skipn_65535 : forall (x : list Z),
  65535 < zlen x -> zlen (skipn (Z.to_nat 65535) x) = zlen x - 65535.
Proof.
  intros x H. unfold zlen in *. rewrite length_skipn. lia.
Qed.

Lemma body_fuel_step : forall (x : list Z),
  65535 < zlen x -> zr_body_fuel x = S (zr_body_fuel (skipn (Z.to_nat 65535) x)).
Proof.
  intros x H. unfold zr_body_fuel.
  rewrite zlen_skipn_65535 by exact H.
  f_equal.
  replace (zlen x / 65535) with ((zlen x - 65535) / 65535 + 1); [lia|].
  replace (zlen x) with ((zlen x - 65535) + 1 * 65535) at 2 by lia.
  rewrite Z.div_add by lia. reflexivity.
Qed.

Lemma nblocks_step : forall (x : list Z),
  65535 < zlen x -> zr_nblocks x = zr_nblocks (skipn (Z.to_nat 65535) x) + 1.
Proof.
  intros x H. unfold zr_nblocks.
  rewrite zlen_skipn_65535 by exact H.
  replace (Z.eqb (zlen x) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.eqb (zlen x - 65535) 0) eqn:E0.
  - apply Z.eqb_eq in E0. lia.
  - apply Z.eqb_neq in E0.
    replace (zlen x - 1) with ((zlen x - 65535 - 1) + 1 * 65535) by lia.
    rewrite Z.div_add by lia. lia.
Qed.

Lemma nblocks_pos : forall (x : list Z), 1 <= zr_nblocks x.
Proof.
  intro x. unfold zr_nblocks.
  destruct (Z.eqb (zlen x) 0) eqn:E; [lia|].
  apply Z.eqb_neq in E. pose proof (zlen_nonneg x).
  assert (0 <= (zlen x - 1) / 65535) by (apply Z.div_pos; lia). lia.
Qed.

Lemma nblocks_one : forall (x : list Z),
  zlen x <= 65535 -> zr_nblocks x = 1.
Proof.
  intros x H. unfold zr_nblocks. pose proof (zlen_nonneg x).
  destruct (Z.eqb (zlen x) 0) eqn:E; [reflexivity|].
  apply Z.eqb_neq in E.
  rewrite Z.div_small by lia. reflexivity.
Qed.





(** ** The machinery pieces, one lemma per unit.

    DISCIPLINE NOTE (this file's hard lesson, 2026-08-19): [vm_compute] /
    [cbv] on the whole goal DIVERGE here — full normalization of the
    walled emitter machinery applied to OPEN arguments duplicates
    continuations under every stuck guard.  The working pattern is the
    tree's own: one equation lemma per machinery unit (closed pipeline
    parts computed by CONVERSION, never by a normalization tactic), guard
    atoms destructed as-spelled with dead branches killed by [lia], and
    the final record equality closed by [reflexivity]'s lazy
    conversion. *)

Lemma zlen_nil : forall (l : list Z), zlen l = 0 -> l = [].
Proof.
  intros l H. destruct l; [reflexivity|].
  unfold zlen in H. cbn [length] in H. lia.
Qed.

(** [tr_stored_block [] 0 last] on an empty bit buffer: the five header
    bytes before patching, at each of the two BFINAL values. *)
Lemma tr_stored_bw_1 : forall ts, ts_bw ts = bw_init ->
  ts_bw (tr_stored_block [] 0 1 ts)
  = {| bw_out := [1; 0; 0; 255; 255]; bw_buf := 0; bw_valid := 0 |}.
Proof. intros ts H. unfold tr_stored_block. rewrite H. reflexivity. Qed.

Lemma tr_stored_bw_0 : forall ts, ts_bw ts = bw_init ->
  ts_bw (tr_stored_block [] 0 0 ts)
  = {| bw_out := [0; 0; 0; 255; 255]; bw_buf := 0; bw_valid := 0 |}.
Proof. intros ts H. unfold tr_stored_block. rewrite H. reflexivity. Qed.

(** [patch_len4] on a five-byte queue keeps the first byte and rewrites
    the LEN/NLEN four. *)
Lemma patch_len4_5 : forall len c1 c2 c3 c4 c5,
  patch_len4 len [c1; c2; c3; c4; c5]
  = [c1; u8 len; u8 (Z.shiftr len 8);
     u8 (Z.lnot len); u8 (Z.shiftr (u32 (Z.lnot len)) 8)].
Proof. reflexivity. Qed.

(** [flush_pending] when the pending queue holds exactly five bytes and
    the bit buffer is drained: move all five.  The queue bytes sit in the
    LHS pattern so [rewrite] can infer them. *)
Lemma flush_pending_bw5 :
  forall c1 c2 c3 c4 c5 ts0 cfg status lastf wrap ls st,
  5 <= zs_availout st ->
  flush_pending
    (mkDSt cfg status lastf wrap
       (set_bw {| bw_out := [c1;c2;c3;c4;c5]; bw_buf := 0; bw_valid := 0 |}
               ts0) ls st)
  = mkDSt cfg status lastf wrap (set_bw bw_init ts0) ls
      (setZ_out (zs_out st ++ [c1;c2;c3;c4;c5])
        (setZ_availout (zs_availout st - 5)
          (setZ_totalout (zs_totalout st + 5) st))).
Proof.
  intros c1 c2 c3 c4 c5 ts0 cfg status lastf wrap ls st Hav.
  unfold flush_pending. cbv zeta.
  unfold tr_flush_bits.
  cbn [d_ts d_strm].
  replace (zlen (bw_out (ts_bw (set_bw
             (bw_flush (ts_bw (set_bw {| bw_out := [c1;c2;c3;c4;c5];
                                         bw_buf := 0; bw_valid := 0 |} ts0)))
             (set_bw {| bw_out := [c1;c2;c3;c4;c5];
                        bw_buf := 0; bw_valid := 0 |} ts0)))))
    with 5 by reflexivity.
  destruct (zs_availout st <? 5) eqn:E1; [apply Z.ltb_lt in E1; lia|].
  reflexivity.
Qed.

(** [read_buf] consuming the whole input (wrap 1, the zlib wrapper). *)
Lemma read_buf_all : forall xin xd xo av ti to ad dt,
  xin <> [] ->
  read_buf 1 (zlen xin) (mkZStrm xin xd xo av ti to ad dt)
  = (map u8 xin,
     mkZStrm [] (xd ++ map u8 xin) xo av (ti + zlen xin) to
             (adler32_z ad false (map u8 xin)) dt).
Proof.
  intros xin xd xo av ti to ad dt Hne.
  unfold read_buf. cbv zeta.
  cbn [zs_in zs_adler zs_done zs_totalin].
  destruct (zlen xin <? zlen xin) eqn:E1; [apply Z.ltb_lt in E1; lia|].
  destruct (zlen xin =? 0) eqn:E0.
  { apply Z.eqb_eq in E0. apply zlen_nil in E0. congruence. }
  replace (Z.to_nat (zlen xin)) with (length xin)
    by (unfold zlen; symmetry; apply Nat2Z.id).
  rewrite firstn_all, skipn_all.
  reflexivity.
Qed.

(** [read_buf] consuming one full 65535-byte chunk. *)
Lemma read_buf_part : forall xin xd xo av ti to ad dt,
  65535 < zlen xin ->
  read_buf 1 65535 (mkZStrm xin xd xo av ti to ad dt)
  = (map u8 (firstn (Z.to_nat 65535) xin),
     mkZStrm (skipn (Z.to_nat 65535) xin)
             (xd ++ map u8 (firstn (Z.to_nat 65535) xin)) xo av
             (ti + 65535) to
             (adler32_z ad false (map u8 (firstn (Z.to_nat 65535) xin))) dt).
Proof.
  intros xin xd xo av ti to ad dt Hlt.
  unfold read_buf. cbv zeta.
  cbn [zs_in zs_adler zs_done zs_totalin].
  destruct (65535 <? zlen xin) eqn:E1; [|apply Z.ltb_ge in E1; lia].
  reflexivity.
Qed.


(** The one reduction used inside the trip proofs: beta/iota plus record
    projections and plain booleans.  Comparisons are deliberately NOT
    unfolded — [cbn] partially evaluates a one-sided [Z.eqb] into a stuck
    [match], destroying the spelling every subsequent [replace] needs; all
    comparison atoms are handled by [replace]/[destruct] at their stable
    spellings instead. *)
Ltac zcbn :=
  cbn [andb orb negb fst snd
       bw_out bw_buf bw_valid
       d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype ls_strstart ls_blockstart].

(* ==========================================================================
   3.  One dst_step trip, three cases, each state exact.
   ========================================================================== *)

(** Case FINAL-EMPTY. *)
Lemma dst_step_l0_empty :
  forall cfg status lastf ts ls xdone xout aout tin tout ad dt,
  ts_bw ts = bw_init ->
  ls_strstart ls = ls_blockstart ls ->
  5 <= aout ->
  dst_step Z_FINISH 32768
    (mkDSt cfg status lastf 1 ts ls
       (mkZStrm [] xdone xout aout tin tout ad dt))
  = (false, 1,
     mkDSt cfg status lastf 1 (set_bw bw_init ts) ls
       (mkZStrm [] xdone (xout ++ zr_stored_hdr 1 0) (aout - 5)
                tin (tout + 5) ad dt)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZReproL0 ()) [] "#%mjp%1p%2p%3p%4p%5p%6p%7p'2g0000g001PS10Q1!s1$ng003Ig004fS11Q10O1Q!s-+0!s%/g005FS12g005`S13g007=S14f8O1g008XS15O3Q12!sR%:8S16!sB&;[S17f8O1O3g00=@S18g00=\S19g00>:S1:g00>_S1;g00?DS1<O1O1S1=O1S1>f6O2g00?iS1?Q13Q15!s+$2g00@GS1@Q1@g00@gS1AQ10O2S1Bg00AGS1CO2S1DQ1AQ1Dg00BdS1Ef8g00CAS1Fg00CaS1Gg00D>S1Hf!uk$9Q1;Q1:!s+$=O1!s$%S1IO2!sB$:Q!tk'JO2S1K!ti$E_S1LQ1BQ1CQ1L!t>$0g00F?S1Mg00F_S1NO4S1Og00G=S1Pf?f>f=!sw$<O1f<f;g00HZS1Qg00J9S1R!wI$f:f9f8f7f6f5f4O8O7S1SO4S1T!uJ+JYS1UQ1Eg00K7S1Vg00LSS1WQ1VQ!uQ$N5S1XQ16f;O1Q17f;O1O2S1Yg00NRS1ZQ!t:&O1S1[O2S1\Q1Xf8Q1KO2O2O2S1]!v3'!s%M<!vU'^!v`'!s$5S1_!v[$OlS1`Q1`Q1Ug00PIS1aQ1]Q1N!sD$PfS1bQ1ag00QDS1cQ1cO2S1dO1S1eO2Q1aQ1cg00RaO2S1fO2Q!sU$!sh$\O2S1gO1O2O2Q1TQ!wj7T@S1h!s4%Q1UQ1dQ1g!xY&<O1Q1Nn010!s#$20000S1iO4!sU$C!t4$!s^%aQ1Y!u#$S1j!tH$X!s+$V!s=$]O2S1kO2!so01S1l!sX$!sr'jg00T`S1mg00VES!}O$WdS1og00Y@S1pg00Z]S1qQ1]g00\?S1rQ14g00]^S1s!x4'Q1NQ1if<O4S1tO1S1uO1!vf$_CS1vQ1uO1Q1H!s-$O3Q1tO2Q1SO2O1S1wg00`bS1xg00bAS1yQ1GQ17g00chS1zQ1wO1S1{O1S1|Q1kO2Q1{!t%$eDS1}g00feS1~g00hES2!#38%hbS21g00j@S22!sh%23!~r$k^S24g00m>S25Q1{O1Q!s}%3O3g00n_S26Q1Xg010DS27Q23O1!tD$g011gS28!{D$13LS29!sC,Q23!zt%Q1wO2!w:0101S2:Q1}Q1~Q!tn$Q21g014oS2;!#5J&g015LS2<g016kS2=g018KS2>Q2:O1Q1lQ22!s1$O3S2?O3S2@!sZ$9iS2A!#66'2<Q2?O3O3Q!u9$Q27Q2@!se$O2Q!u/$Q29!s9/@!u&&2:!u$3O4!yL1!s41!{75Q1h!zy'O4S2BQ!#3q2Q1oQ15f<O2f;Q1Q!yM'f:!v1%f9g01:F!{e-O2S2CO3!~r&>O2f7Q1Gf6!s2%!#4D%O4S2DO3i201bpB0120Q1?!t]$7f:!#9@%2Q!#70&Q1Ef8Q1F!yv$HQ15O1Q!#6^$JO2S2E!}c&!sQ%UQ1E!|X$!#5$%Q1Xf0!#4v+2FQ1[O2S2!s?$8Q2E!#4d%2HQ1_O2Q!#3a&Q1aQ2H!}%&eO2Q!#32,2HQ2GO2S2I!#32=Q!#3,12I!#3,>2J!#3,72F!vq&K!t[$X!s+$VQ2FQ2HO2S2L!#3,32M!#3,-2KQ1mQ1n!x5$pQ1q!sg$rQ14Q!~b12J!~b$2NO1S2OO1O2Q1vQ2O!~]%!s8$3Q2N!~],2PQ1xQ!~S'Q1zQ2PO1S2QO1S2RQ2LO2Q2QO2!|O2!{w$!sO$SO1Q24Q25Q2QO1Q!sZ%!{k1!sI$L!{k0!s9,S!{k'P!}o7T!tF4;!|~0=Q2>Q2TO1Q2M!tb$T!}[%UO3S2VO1Q!}V2U!ti2!sI$M!ti0!s9,V!ti'T!}VR!{{%11z!{{$1g01;^S2W!x{$!{e%N!{`/XO2!#Av$Q1>Q2XO3g01<8S2Y!s9&!|U59f0O2!zj-OQ1Pf@f?f>!#?B'=f<!~G/;!#?:-O8O7S2ZO4S2[!}#>Q17f!{L$!s,$O2S2\!}+&]Q1X!tS%!}'%^!}'6^!}':^Q2]O2S2_!}'&2[!}'F_!}'@`!}'9\!}'&!t[%X!s+$VQ2\Q2^O2S2b!}'20S2c!}'0a!}'4^!}'9`f=O4S2dO1S2e!}'+e!}'&e!}'%dO2Q2Z!}'%f!}'4fO1S2gO1S2hQ2bO2Q2g!}'9!sO$i!}',gO1Q!sZ%!{@1!sI$b!{@0!s9,i!{@'f!}'7j!}'HjO1Q2c!tb$j!}'%kO3S2l!}'5k!ti2!sI$c!ti0!s9,l!ti'j!#;[Z!#;E$!{t0!#;E%=O2!{|2!#;E%:Q!#;3&9!#;#$8Q1Gf7!s2%!|?&O4O3!~-%Q2W!y9$d!}n&AQ1MQ1dO3Q2Y!s4'A!}i3:!ss$S2m!}m3Af@f?!}m+>f=!to/<!}o/!}m%nO4S2o!}mB=!}m%=!}m%p!}m&qQ1X!tW+r!}q%s!}q6s!{m&bf0!{4%!}u-sQ2qO2S2t!}u'o!}uAf0Q2t!}t@u!}t9p!}t&v!t^$X!s+$VQ2pQ2sO2S2w!#;y4x!}t0v!}t4s!}t9uf>O4S2yO1S2z!}t+z!}t&z!}t%yO2Q2n!}t%{!}t4{O1S2|O1S2}Q2wO2Q2|!}t9!sO$~!}t,|O1Q!sZ%!|11!sI$w!|10!s9,~!|1'{!}t630!}tG3!s4$xQ22!s1$O3S3!s'$2!}t431!ti1!sI%x!ti/!s9,32!ti&30!}ta!{{0!}t&>O2!|'2!}t&;!}t%2rf9Q1G!#F-'!|?%!}m+0!}m'f!}m,hQ1f!}m,h!}m6;!|<%33!}m3BfAf@!}m+?f>!th/=!}o/!}m$34O4S35!}mB>!}m%>!}m$36!}m%37Q1X!tW+8!}m$39!}m539!}m'Q1MO1O2!#>c$b!sB&37O2S3:!}m&35!#<dBMQ3:!}n?3;!}n836!}n%3<!t_$X!s+$VQ36Q39O2S3=!}n43>!}n/3<!}n339!}n83;f?O4S3?O1S3@!}n'3@!}n%!s8$3Q3?O2Q34!}n$3A!}n33AO1S3BO1S3CQ3=O2Q3B!}n8!sO%D!}n+3BO1Q!sZ%!|'1DO1!so%!|',!s9+3D!|''A!}n7E!}nHEO1Q3>!tb$E!}n%FO3S3G!}n5F!ti2G!s`$!ti0!s9+3G!ti'E!}na!{|0!}n&?O2!|+2!}n&<!}n%38f:Q1G!#<i'!|@%!}n/mQ1A!}t%f0O2S3H!}v&33f0O3!}l'AQ1Ef=!sk%0!#bq%!~$&f1!}u3EfDfC!}u+BfA!to/@!#SC$!}{%!}u%IO4S3J!}uBA!}u%A!}u%K!}u&LQ1Xf>!}u&M!}u%N!}u6N!}u2Q1h!}v,NQ3LO2S3O!}v'J!}vFO!}v@P!}v9K!}v&Q!t`$X!s+$VQ3KQ3!s=$R!}v5S!}v0Q!}v4N!}v9PfBO4S3TO1S3U!}v+U!}v&U!}v%TO2Q3I!}v%V!}v4VO1S3WO1S3XQ3RO2Q3W!}v9!sO$Y!}v,WO1Q!sZ%!|31YO1!so%!|3,!s9+3Y!|3'V!}v7Z!}vHZO1Q3S!tb$Z!}v%[O3S3\!}v5[!ti2\!s`$!ti0!s9+3\!ti'Z!}va!{}0!}v&BO2!|,2!}v&?!}v&Mf=Q1Gf<!}1%!|A&O4O3i222A1pB1122f1!}[,!sP%S3]Q1MO3!z7$0g01<T!sI,1!#:[$M!#Rk$oS3^f2f1O2pB1!z{$_Q3^!sK'!sZ'!sG$!sZ$S3`!sO%Q3`Q3^f3f2!sa'g01=K!s`%f1n20!v,'1!{|$000i231mpB0123i241n!s1$4S3a!tv%Q3_!uG$3!s+$4S3bf0!~<$f!zn$^!~H&p-!sS$1Rg01=kS3cO1Q11Q3cO1g01>W!uh%?5!vp%1g01?SQ10f1O2S3dO4S3eg01@1S3f!sI$g01@OS3gg01A3S3h!s;'A^S3ig01B=S3jQ3jg01B]S3kg01C=S3lQ!sQ&Q3iQ!sG$Q!sB%aS3m!tR%DLS3n!tz$!#oJ%2S3og01DoS3pg01EVS3q!sF$!wz$rO4g01F9S3sO7g01FYS3tQ3jO1Q3g!t<7Q!tS9Q!tN$Q3rg01G;S3uQ3oO4Q3sO7Q!sw&g01Gb!sb7f3O6O8S3vO8g01HF!sJ,kO2S3wg01Hhf0f2!#Cy&M!y='g01IZf0f2!y?&dg01JF!uT$Nf1O3O4S3xi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!y?$8i294__p!s4%9!xu&3^f!v^%Q18!yA%2S3yf3!{4'z!s/%!yi$8!s+$9f!#[;'!#:W0GfFfE!#:W'!}d$!}P,B!#G_$!#:[$!#:W${O4S3|!~F3!sl0!~F&DO2!st2!~F&A!#R|'@!xs&}f?Q1G!{Q&!t:'O4S3~O3f@f1f9O4i2:7__arith!vF$:!s+$2i2;1H!s1$;!vA$!}v'3]Q1h!~k&RQ!|>/Q3dQ!{l&!ybB!ze%NO2S40g01Jeg01KLS41!sD$!{K%<O2S42Q42O3!z,+wQ3x!x[%!xO%!xF%!x>%!s[$!#`'$NQ1Xf0f0O2O!~\%8!#ha$AO1O1!uZ%!sQ/Q17f@!#>P$@O1O2!#K/%!sD%!#`a1!#?72f0!#>{$4!w=$?!w=%44O2O2S45!#>{445!#>{=45Q43O2S46!#>{%!yi2FfEfD!yi+CfB!xs/!yg-f;!yi$47O4!#?cD46!#?c>48!#?c6f!x+'9!uG$X!s+$Vf0Q45O2S4:!#`?34;!#?a-49!#?a245!#?a748fCO4S4<O1S4=!#?a&4=!#?a$!s8$3Q4<O2Q47O2O1S4>!#?a24>O1S4?O1S4@Q4:O2Q4?!#?a7!sO%A!#?a'4?O1Q!sZ%!#=v/!sI$!so$!#=v'!s9,4A!#=v%4>!#?a54B!#?aF4BO1Q4;!tb$BO1O3S4CO3S4D!#?a34C!ti2D!s`$!ti0!s9+4!#LD&4B!#?aB!#432!z60!#43%CO2!z>2!#43%@!#43$44f>Q1G!#I^&!zR&!#`&1!|K%!}B-[!}2OQ1Nf0O2S4EQ3}!}$%F!}$6F!}$?FQ4EO2S4G!#H}&|!|@FG!|@@H!$#g8!#JT$S4I!t`$X!s+$V!{K$FO2S4J!|B5K!|B0I!|B4F!|B9HfDO4S4LO1S4M!|B+M!|B&M!|B%LO2Q3{!|B%N!|B4NO1S4OO1S4PQ4JO2Q4O!|B9!sO$Q!|B,OO1Q!sZ%!zW1QO1!so%!zW,!s9+4Q!zW'N!|B7R!|BHRO1Q4K!tb$R!|B%SO3S4T!|B5S!ti2T!s`$!ti0!s9+4T!ti'R!|BD3~!{A3G!xc,U!{L/4U!{LLf0Q1XfA!#9M%V!{K%W!{K6W!{K?W!|5%X!#9L8HfGf!$#8'!~H%!~4,C!#@9-!#9L$Y!#9LGX!|2@Z!|254I!u<$X!s+$!|#%WO2S4[!|#5\!|#BW!|#9ZfEO4S4]O1S4^!|#+^!|#&^!|#%]O2Q4Y!|#%_!|#4_O1S4`O1S4aQ4[O2Q4`!|#9!sO$b!|#,`O1Q!sZ%!z<1bO1!so%!z<,!s9+4b!z<'_!|#7c!|#HcO1Q4\!tb$c!|#%dO3S4e!|#5d!ti2e!s`$!ti0!s9+4e!ti'c!#9CR!z,0!#9C%EO2!z52!#9C%B!#9C%Vf@Q1G!#B>%!zI'!#9C,1EQ3}!y++!#\f'1EQ4V!s=$!#\n2Q1XfC!|e&f!sH-!}@5!{;%!s/&f1Q1XfD!s_&g!{@6!$1V$:!s%O<!$;~14i!$<;54jO2Q4hQ4j!t@3k!~m6k!#3~%l!~p64l!~f9KfJfI!~f+HfG!wW/F!#Vp$!~l%!~f%mO4S4n!~iFl!~i@o!~i9k!~i$k!wF,!uJ&!s-%!z100S4p!|,5q!#3'Ak!#3'8ofHO4S4rO1S4s!#3''s!#3'%s!#3'$rO2Q4m!#3'$t!#3'3tO1S4uO1S4vQ4pO2Q4u!#3'8!sO$w!#3'+uO1Q!sZ%!}@1wO1!so%!}@,!s9+4w!}@'t!#3'6x!#3'GxO1Q4q!tb$x!#3'$yO3S4z!#3'4y!ti2z!s`$!ti0!s9+4z!ti'x!#3'R!zJ0!#3'%HO2!zR2!#3'%E!#3'%gfCQ1GfB!#3'$!zf&O4S4{O3i2<2A2pB112<!#]x,Q1X!sV&!|?&|!#^$$3aQ3bf0Q!~A$!#[w%!s3%!#[x,!#R[1e!#R[+!#YVU!#RZ%oQ3rO3Q3pQ40!#Y\1Q3vO8!#Rb@!#Wr1!$<:%!uT'Q!#We@!#5K7XfF!#5C%}Q!#41$}!#415~!#415~!vp%50!#41550!#418MfLfK!#41'!xq$!x],H!#X[$!#45$O8S51O7S52O4S53!#44D50!#44>54!#448~Q1X!s+$!#44'!uM%!s-%!#44155!}6456!#44A~!#44754fJO4S57O1S58!#44&58!#44$!s8$3Q57O2Q52O2O1S59!#44259O1S5:O1S5;Q55O2Q5:!#447!sO%<!#44'5:O1Q!sZ%!~I0!sI$!so$!~I+!s9,5<!~I&59!#4455=!#44F5=O1Q56!tb$=O1O3S5>O3S5?!#4435>!ti2?!s`$!ti0!s9+5?!ti'=!#44R!zM0!#44%JO2S5@!zX2!#47%G!#47%}fEQ1G!#>e&5A!zo%O7O4S5BO3fFf1f?O4!#_T,<!#_O,<!#4L%4|!#_O$!#dI%EQ1N!}9$S5CO!$4>,5CO!$4>=!~,,f!#KB$!}r35D!}r55D!}r&E!}h&!}m'E!}m9LfKfJ!}m+IfH!v;/!}k-fAO8O7S5F!#J`@5E!}_>G!}_85DQ1X!s+$!}_'!u:&!s-%!sk3H!#Jr11S5I!}_A5D!}_9GfIO4S5JO1S5K!}_+K!}_&K!}_%JO2Q5F!}_%L!}_4LO1S5MO1S5NQ5HO2Q5M!}_9!sO$O!}_,MO1Q!sZ%!{t1OO1!so%!{t,!s9+5O!{t'L!}_7P!}_HPO1Q5I!tb$P!}_%QO3S5R!}_5Q!ti2R!s`$!ti0!s9+5R!ti'P!}_S!z?0!}_&IO2!zG2!}\&F!#jD'E!#>h$DQ1G!#J'%!zb'!$3S34I!}&/4I!}&E!#~x$S5S!|i+f0!|]0f!#;K&!#:]?f0!{s>T!{s4f!#iJ'N!{r,!#W,%!s-%!sj3UO2S5V!s<3W!{u-f0!{t31!#~h85T!#:U$XO1S5Y!{t+Y!{t&Y!{t%X!#:U,Z!{t4ZO1S5[O1S5\Q5UO2Q5[!{t9!sO$]!{t,[O1Q!sZ%!z11]O1!so%!z1,!s9+5]!z1'Z!{t7^!{tH^O1Q5W!tb$^!{t%_O3S5`!{t5_!ti2`!s`$!ti0!s9+5`!ti'^!{tD5B!zl25S!#8p/S!zl@f0!#8K,M!#8@0!#C>$S5a!#8C4NfMfL!#8C'!}6$!|z,I!#C4-!#8C$b!#8C-2BQ!#6h:!yr:!t7+O4S5cO1S5d!yw+d!yw&d!yw%cO2Q5b!yw%e!x1He!t2%22!s1$O3S5fO3S5g!x15f!x12g!s`$!x10!s9+5g!x1'e!#5#R!v{0!#5#%KO2!w'2!#5#%H!#5#'G!#4s$FQ1G!#53'!wF%O4S5h!y<+!$pv%pg01KoS5iQ1!#3l+!s4&N!s/49Q4iO1S5j!s7&5j!tX'O3!s$'S5k!#3t%3S5l!$q}$!y|$!xgK!$KO&v!$qc$H!s6$!xB2m!xBHm!xB,m!xB%nO3S5o!xB5n!xB2o!xB5!s9+5o!xB'm!#?&2O4Q!w%2!t2&!v~6g01LOS5pQ1N!sG+5pQ1F!{Q'^O1S5q!uf%r!sG+g01MfS5s!s]$O1S5t!sb/g01NDQ!sD+Q!sf'u!wn7v!tm+!whI!#9O%N!wS3w!wSHw!wS,w!wS%xO3S5y!wS5x!wS2y!wS5!s9+5y!wS'w!wS:i2=1l!wX$=!wX$C!#IM9!#3s9JO4S5zO2S5{fI!u\05!w#$v!ty0!wX$|!#Sv$!t|,1O1!s9%51!t|%O7S5}!tY$!w?<f!$OBF!|0%NQ22!|3%S5~O3S60!vr5~!vr1!sI$!vr1!s9,6!$`z%f0!vq<>1d!vq$>Q2W!u84!v}3!#MB<5vO3S61!#ME$!#M;-!#:Z%!zR;!t04!wb&61Q26Q4}Q28Q5A!w5+S62O7S63!vpD!#BE+Q62O3S64O3S65!vm464!vm25!vm5!s9+65!za&63!#8R4Q5BO3e!uc?5}!|mH}!|m,}!xy$66O3S67!u256!u227!u25!s9+67!|m'}!u2=m!|`9pQ5v!#37+zO2S68fIQ51O7O1g01O\!x-,!#5\&rQ5tQ5uQ5z!#[O1IQ51Q1!$36@!$:1WQ3uQ42!#_N%S69!#_Q'69!#_QB!t^$8Q1>f0O2Q3y!#_@-f0fGf@O2!$31&8Q1>Q5|O2eO=O6!#6oBPg01Q8Q52!vG$RU!s0'T5!s0$!x_$2O1Q68Q1z!s9&2!s-$O7O1S6:!yIG6:!yI+6!${6$6;O3S6<!yI5;!yI2<!yI5!s9+6!#[N&6:!{UW!#9f$68!#J>&6!#\#G6=!uB,!#\#$6>O3S6!#\#46!#\#1!sI$!uB2!s9+6!#\#&6=!uB=qQ1NQ5!%$E$UX!#92,!{c%Q5jQ5jO6!xdE!#G$35l!#F^'lO!#F^$l!#AB$zO!#MW'6@!v?H@!v?,@!v?%AO3S6B!v?5A!v?2B!v?5!s9+6B!v?'@!v?=4Q5zO1S6Cg01VofJfAO2!v+,!#S7'MQ5aO!#Ri0!v@D6C!v@'6C!v@%!s8$!v@2D!v@HD!v@,D!v@%EO3S6F!v@5E!v@2F!v@5!s9+6F!v@'D!#O'GeQ5Sf0O!#3o$;Q4I!s3-!vP2!#VV,!v?$!#Nt-4!%$v&!#wE@4!#pp,!#Um26!#_N81NQ!#V&36!%&T&!#O7P6GfHO4S6IO1S6J!x8+J!x8&J!x8$6I!#vh+6K!#V'26KO1S6LO1S6M!#U#$6L!#V'7!sO%NO!#V'&6LO1Q!sZ%!x;1N!#V'3!s9,6N!x;'KO!#V'46O!y~HOO1Q6H!tb$O!y~%PO3S6Q!y~5P!ti2Q!s`$!ti0!s9+6!$5Y&6O!y~D4{!y~$C!yq=!#r_'5CQ!#gY66R!#gY46R!xs$S6S!#rM56S!#g^8J!#gR$!#=|%GfF!#DW-!$#V,f?O8O7S6T!$3@F6SO!#rG=6U!{>86RQ1X!s+$!#^r&!uG&!s-%!vq00S6V!xm5W!{kA6R!{k9UfGO4S6XO1S6!#^p'6!#^p%!s8$3Q6XO2Q6T!{k%!#^p36ZO1S6[O1S6\Q6VO2Q6!#^p8!sO%!#^p+6[O1Q!sZ%!z$1]O1!so%!z$,!s9+6!#^p&6!#^p66!#^pG6^O1Q6W!tb$!#^p$6_O3S6!#^p46!#^p1!sI$6!#^p/!s9,6!#^p&6^!#YeR!zG0!#Ye%G!#Y?$!zO-!#L$%D!#rD%ffBQ1G!$<K%!zc'O4O3e!#q}$n0112001!tQ%f0!$PI%!#rI$!$Eq@N!$Eg&6a!|y6a!|y&b!|y7bO!$E_L6b!|9@c!|99a!|9$a!tw&6aO2S6d!#P;10S6e!{wBa!{w9cfDO4S6fO1S6g!{w+g!{w&g!{w%f!$ET+6h!{w4hO1S6iO1S6jQ6dO2Q6i!{w9!sO$k!{w,iO1Q!sZ%!z41kO1!so%!z4,!s9+6k!z4'h!{w7l!{wHlO1Q6e!tb$l!{w%mO3S6n!{w5m!ti2n!s`$!ti0!s9+6n!ti'l!{wD3~O3eQ4U!#8d-[!s3-3K!s3,!$Zm$!{E:2!{E'f!sq/d!s3-2X!#9q:Ef7Q!%Ce$!#8v0>!%:C$!#8v%;f:!}M/!%R_,f3!#8v$oO4S6p!|j:!$qz&:O1!s,&O2S6q!$Y}$6rQ1X!tT&!}7%!%/]56!%/]&!%:P16sQ6rO2S6!%/Y&6p!}:CdQ6!%/Z?6!%/Z86!$:;$S6v!t[$X!s+$VQ6qQ6sO2S6!%/Z46!%/Z/6!%/Z36!%/Z86uf;O4S6yO1S6!%/Z'6!%/Z%!s8$3Q6yO2Q6o!}E%!%/Z36{O1S6|O1S6}Q6wO2Q6!%/Z8!sO%!%/Z+6|O1Q!sZ%!{Z1~O1!so%!{Z,!s9+6!%/Z&6!%/Z67!%/ZG70O1Q6xQ22!s1$O3S7!s'$!%/Z47!%/Z1!sI$6!%/Z/!s9,72!ti&7!%/Za!{u0!#:L%;O2!{}2!#:L%8!#m3'!%:D&Q1Gf5!s2%!|@&O4S73O3eQ16f:O1f1O6Q14f;O1f!#Nj3EQ27!wt$oO1S74O1S75!%Nj,4g01XH!sD&6O1O!%Ny-77!{{&!}O>6!yJ$!se$8!}X$Q78!}Y$79Q1Zg01YdQ74O1!s:%:Q1XQ75Q7!#]A%S7;!}f57;!}f97;Q7:O2S7<!}fN7<!}f?7=!}f87!%1$$S7>!t[$X!s+$VQ79Q7;O2S7?!zh5@!}f/7>!}f37;!}f87=Q76O4S7AO1S7B!}g'7B!}g%!s8$3Q7A!}g,7C!}g37CO1S7DO1S7EQ7?O2Q7D!}g8!sO%F!}g+7DO1Q!sZ%!{|1FO1!so%!{|,!s9+7!#S%&7C!}g7G!}gHGO1Q7@!tb$G!}g%HO3S7I!}g5!$/R1!sI$7@!ti0!s9+7I!ti'G!}gR73O3S7JeQ7J!#^-%g01[AQ1cQ1_Q6oO3!sI$ei2?2HapB012?i2@3Hss!s3$@i2A3Hbw!s3$Ai2B2dt!s2$Bi2C2a!#kE$Ci2D4tou!s@%Di2E3ti!$zd$Ei2F4a!sA'Fi2G4x!s4'Gi2H5xdon!#E}$Hi2I2l!tE%Ii2J2t!s2%Ji2K5lastf!s5$Ki2L6statu!sE%Li2M3cfg!s3$Mo").
Qed.

(** Case FINAL, nonempty. *)
Lemma dst_step_l0_final :
  forall cfg status lastf ts ls xin xdone xout aout tin tout ad dt,
  ts_bw ts = bw_init ->
  ls_strstart ls = ls_blockstart ls ->
  0 < zlen xin <= 65535 ->
  zlen xin + 5 <= aout ->
  dst_step Z_FINISH 32768
    (mkDSt cfg status lastf 1 ts ls
       (mkZStrm xin xdone xout aout tin tout ad dt))
  = (false, 1,
     mkDSt cfg status lastf 1 (set_bw bw_init ts) ls
       (mkZStrm [] (xdone ++ map u8 xin)
                ((xout ++ zr_stored_hdr 1 (zlen xin)) ++ map u8 xin)
                (aout - 5 - zlen xin) (tin + zlen xin) (tout + 5 + zlen xin)
                (adler32_z ad false (map u8 xin)) dt)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZReproL0 ()) [] "#+/{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g001PS10Q1!s1$ng003Ig004fS11Q10O1Q!s-40!s%/g005FS12g005`S13g007=S14f9O1g008XS15O3Q12!sR%:8S16!sB&;[S17f9O1O3g01<TS18g01<oS19g00F_S1:g00NRS1;!sL$2g00=@S1<Q!s7%g00=\S1=g00>:S1>Q!s%Lg00?DS1?O1!s$/S1@!s71!s;%AO2O2Q1<g00CaS1BQ1;f:O1Q1=!sp%>_S1CQ!ss%S1DO1S1EO2f7O2!ul$!vT%f;g00J9S1F!s5$O3S1Gg00?iS1H!vx,F!w028Q19Q1:Q1;f0O1!tT$!s2&Q!te+Q!t`%1O1Q!tF$;O2g01\aS1Ii202HapB1120i214Hlen!s4$1i223xinpB0122!t6/!tR'O1S1J!t-&J!t;2J!t7%:!t7$;^S1K!xy$J!ug&0!sp$J!xC%8S1L!s9'0!t7+f0O2S1MQ1<f0!t'+I!ti'31z!tg$3!tg-:O2S1N!tP$:!sX$S1OO2p-0p-0Q1Fg01=kS1P!v[&PO1g01?5S1Q!uD$g01@1S1R!s3+OS1Sg01A3S1T!s;'A^S1Ug01B=S1VQ1Vg01B]S1Wg01]>S1XQ!sQ&Q1UQ!sG$Q!sB$C=S1Y!sB;aS1Z!{_$1EVS1[!v$%O2S1\g01DoS1]Q1\O4g01F9S1^O7g01GbS1_!sw7f2O6!sH$FYS1`Q1VO1Q!sP:3O6S1aO8g01HF!sH,WO2S1bg01Hhf0f2Q1Kg00@gS1cg00F?S1d!x2&cg01IZf0f!w`$dO3dg01JF!u6%f1O3O4S1ei244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__p1!xK$7i284__p2!s4$8!x8'8Q1Nf0O2f2pB1000!y&$7!s+$8f0Q1IQ1Of1O3i297__arith!t'$9!sm$1Q1Jf0O6i2:1H!s>$:f1O!t?%0!sH%f<f0f2f1O8i2;1E!s;$;g01]bS1fQ1GO1S1geQ1gQ1HQ13Q15!s+$2g00@GS1hQ1hQ1cQ1!{$$ig00AGS1jO2S1k!s>$kg00BdS1lf:g00CAS1mQ1Bg00D>S1n!}q%=Q1CQ1>!s+$D!#3o+oO2!#3[$!#3S'pO2S1qO2g00E_S1rQ1iQ1jQ1r!tQ%Q1dQ1:O4S1sg00G=S1tfBfAf@!sm$?O1f?f>g00HZS1uf=f<f;f:f9f8f7f6O8O7S1vO4S1w!u0+JYS1xQ1lg00K7S1yg00LSS1zQ1y!u<%N5S1{Q16f>O1Q17f>O1O2S1|Q1;f=!s2%}Q1{f:Q1qO2O2O2S1~!uh'!s%M!uv%20O1S2!#793!s$,S22!v;$OlS23Q23Q1xg00PIS24Q1~!|y$g00PfS25Q24g00QDS26Q26O2S27O1S28O2Q24Q26g00RaO2S29O2Q!sU$!sh$}O2S2:O1!#4Q$wQ!wJ4g00T@S2;!wX'xQ27Q2:!x9&?O1Q1:n010!s#$20000S2<O4!sU$j!t4$!s^$24Q1|!~z%2=!tH${!s+$y!s=$~O2S2>O2!so01S2?!sX$!sr'=g00T`S2@g00VES2Ag00WdS2Bg00Y@S2Cg00Z]S2DQ1~g00\?S2EQ14g00]^S2F!#9u+:Q2<f?O4S2GO1S2H!#<j%_CS2IQ2HO1Q1n!s-$O3Q2GO2Q1vO2O1S2Jg00`bS2Kg00bAS2LQ1BQ17g00chS2MQ2JO1S2NO1S2OQ2>O2Q2N!t%$eDS2Pg00feS2Qg00hES2R!v|%hbS2Sg00j@S2T!sh&UO1g00k^S2Vg00m>S2WQ2NO1Q!s}%3O3g00n_S2XQ1{g010DS2YQ2UO1!tD$g011gS2Z!{9$13LS2[!sC,Q2U!zw%Q2JO2!w:0101S2\Q2PQ2QQ!tn$Q2Sg014oS2]!#=L&g015LS2^g016kS2_g018KS2`Q2\O1Q2?Q2T!s1$O3S2aO3S2b!sZ$9iS2c!#>8'2^Q2aO3O3Q!u9$Q2YQ2b!se$O2Q!u/$Q2[!s9/b!u&'\!u$3O4!yL1!s41!{75Q2;!zy'O4S2dQ!#3[2Q2BQ15f?O2f>Q1u!yM+!v/$f<g01^;S2e!#DM&1LOS2ff=O4S2gO3!vV'!sS$;g01:FS2h!|;,!#3M%O3Q!sT$1{!#3T%EO2!sC+Q1Bf9!s4/Q1Bf8!sJ1g01^WS2if7Q2;!sr$!#5I$O4S2jO3i2<1bpB012<Q1H!tz$7f=O!#F\$2Q!#7s&Q1lf:Q1m!t2$nQ15O1Q!#7N$pO2S2k!~s&!sQ%xQ1l!}h$!#6,%Q1{f0!#5{+2l!#5{+2m!uM%2k!#5{%2nQ2!x-$!#4u%Q24Q2n!~=%!#4S$!#4F+2nQ2mO2S2o!#4F=Q!#4A2o!#4A?p!#4A72l!#4A%q!t[${!s+$yQ2lQ2nO2S2r!#4A4s!#4A/qQ2@Q2AQ2BQ2CQ2D!u2$EQ14Q!#3v1p!#3v$tO1S2u!xD$2IQ2u!#3q%u!#3q$t!#3q,vQ2KQ!#3g&Q2MQ2vO1S2wO1S2xQ2rO2Q2wO2!}c2!}3$!sO$yO1Q2VQ2WQ2wO1Q!sZ%!}#1!sI$r!}#0!s9,y!}#'v!#3'6z!tF4]!~:0_Q2`Q2zO1Q2s!tb$z!~o%{O3S2|O1Q!~j2{!ti2!sI$s!ti0!s9,|!ti'z!~jR2jO3!#HH&!#IJ$!{_%:!{Z/}O!#I]'EQ2}O3Q!#IX%E!|J6;f0O2!z[-sQ1tfCfBfA!#@1'@f?Q1uf>!#@-0O8O7S2~O4S30!|n>Q17f!{7$!s,$O2S31Q1;!}#&32Q1{!tQ%!|r$33!|r533!|r933Q3!sZ$4!|r&30!|rE34!|r?35!|r831!|r%36!t[${!s+$yQ31Q33O2S37!|r20S38!|r/36!|r333!|r835f@O4S39O1S3:!|r'3:!|r%!s8$3Q3!uy$~!|r$3;!|r33;O1S3<O1S3=Q37O2Q3<!|r8!sO%>!|r+3<O1Q!sZ%!{/0!sI$!so$!{/+!s9,3>!{/&3;!|r63?!|rG3?O1Q38!tb$?!|r$3@O3S3A!|r43@!ti2A!s`$!ti0!s9+3A!ti'?!#<^Z!#<H$!{r0!#<H%@O2!{z$!#<H1=Q!#<C&Q2ff>O4S3B!#<>1<Q!#<90>!#<9%!sO$!#<9$;!#;m'>!#<9&:!s4/!#<J%!sJ02if8Q2;!sm$!}Q%O4!#30/cQ2!#X=&cQ1dQ27!~u&!s4$1c!~u3<!t/$S3C!~y3DfCfB!~y+Af@Q1uf?!~{1!~y$3DO4S3E!~yB@!~y%@!~m%FQ1;!#3,&GQ1{!tU+H!~}%I!~}6I!~}&5!#Yw%!#3%-IQ3GO2S3J!#3%&E!#3%@f0Q3J!#3$?K!#3$8F!#3$%L!t^${!s+$yQ3FQ3IO2S3M!#<t33N!#3$/L!#3$3I!#3$8KfAO4S3OO1S3P!#3$'P!#3$%P!#3$$OO2Q3D!#3$$Q!#3$3QO1S3RO1S3SQ3MO2Q3R!#3$8!sO$T!#3$+RO1Q!sZ%!}=1TO1!so%!}=,!s9+3T!}='Q!#3$6U!#3$GUO1Q3N!tb$U!#3$$VO3S3W!#3$4V!ti2W!s`$!ti0!s9+3W!ti'U!#3$`!{y0!#3$%AO2!|%$!#3$1>!#3$/?O4S3X!#3$1=!#3$1?!#3$&X!#3$$3H!s<+Q1Bf;!s4/!#32%!~y&?!~y'9!~y$XO3!}Q%!~y+<!~y'9!~y+2;Q29!~y+!|%&!~y1=!}J&Y!~y3EfDfC!~y+BfAQ1uf@!~{1!~y%ZO4S3[!~yBA!~y%A!~m%\Q1;!#3,&]Q1{!tU+^!~y%_!~y6_!~y'Q1dO1O2f0!~y,_Q3]O2S3`!~y'[!#>|A1dQ3`!~z@a!~z9\!~z&b!t_${!s+$yQ3\Q3_O2S3c!~z5d!~z0b!~z4_!~z9afBO4S3eO1S3f!~z+f!~z&f!~z%eO2Q3Z!~z%g!~z4gO1S3hO1S3iQ3cO2Q3h!~z9!sO$j!~z,hO1Q!sZ%!}71jO1!so%!}7,!s9+3j!}7'g!~z7k!~zHkO1Q3d!tb$k!~z%lO3S3m!~z5l!ti2m!s`$!ti0!s9+3m!ti'k!~za!{z0!~z&BO2!|&$!~z2?!~z0@O4S3n!~z2>!~z2@!~z'n!~z&^!s<+Q1Bf<!s4/!#33%!~z&@!~z':!~z$nO3!}R%!~z-3C!z@$KQ1cf0O2S3o!#3&%3Yf0O3!~x'cQ1lf?!#n/$0!#sN%!#34%f1!#3%2HfGfF!#3%'EfDQ1u!#B@$!#3/+!#3%$pO4S3q!#3%AD!#3%$D!~u%rQ1;fC!s2%sQ1{f@!#3%%t!#3%$u!#3%5u!#3%1Q2;!#3&+uQ3sO2S3v!#3&&q!#3&Ev!#3&?w!#3&8r!#3&%x!t`${!s+$yQ3rQ3uO2S3y!#3&4z!#3&/x!#3&3u!#3&8wfEO4S3{O1S3|!#3&'|!#3&%|!#3&${O2Q3p!#3&$}!#3&3}O1S3~O1S40Q3yO2Q3~!#3&8}O1S41!#3&+~O1Q!sZ%!}?0!sI$!so$!}?+!s9,41!}?'}!#3&542!#3&F42O1Q3zQ2T!s1$O3S43O3S44!#3&343!ti24!s`$!ti0!s9+44!ti&42!#3&`!{{0!#3&%EO2!|'$!#3&1B!#3&/CO4S45!#3&1A!#3&1C!#3&%!sO$1{Q3t!s<+Q1Bf?!s4/Q1Bf>!#3&'C!#3&&=Q2;!sf$!}S%O4O3i2=2A1pB112=f1!~g,!sd%S46Q1dO3!ty&18!sG,1f0O2S47!sF&9f2f1O!#sQ%S48Q19!sI%!sX,!sG$S49!sX$S4:!sR%Q4:Q19f3f2!sd'g01=K!sc%f1n20!w:'1!}1$000i2>1mpB012>i2?1!#|J$?S4;!tu&48!uF$>!s+$?S4<f0f@Q1Ef1!tx%!#3U$!#u^&!#dj%KoS4=Q1Pg01`9g01`eS4>!sA%aNS4?!s1%b7S4@Q4@g01bVS4AO1!vz$!sP$Q!sK$Q4@Q!s>$2!s6'AO2!#jF$1c5O2!xw$!#IV$!#|-+>WS4B!sS$B!t6%?SS4CQ10f2O2f2Q!#|K%O4f2Q!s>%!vi$DO4S4EQ!#|\%Q1S!#z@6Q!#{z8Q!#{u&DLS4F!z5$!x?$GQ1]Q!#|-%!xp$HO4Q1^O7Q!#{O'!t5XcaS4I!uY$!#zz$!#vy%2S4JQ4H!v=$G;S4KQ4G!t?&S4L!tBDX!tYTQ1\Q1]Q4J!uM+!#}n84O6S4M!um/!sN95O6O8O8O8Q1bQ1e!#}7$!#}'$!#|z&@4__x!#{a$@i2A4__x!#|z$A!#}6$!#}-0!s%%9f!$,;$!$+8$!s3&f2O2S4N!$'c+2O2f4O2f6!#}Y'!s+/12@!s+$A!#}q2!#=p$!#=h0JfIfH!#=h'GfFQ1u!#A+$!#=l+O8O7S4OO4S4P!#5S2!sf0!#5S%GO2!sn$!#5S1D!#5S/EO4S4Q!#5S1C!#5S1E!#5S&Q!#YU'B!z^&R!sF+Q1BfA!s4/Q1B!~K&!s<,2if?Q2;!sp$!uH%O4S4SO3!$1h%EO!$1h$fB!s4&f1f:f;O7!$%3&212=!$%#$!w~$=!#57%46Q2;!#6$%!~@%!~>'Q4D!}Y,!zXAg01JeS4Tg01KLS4U!|>-?O2S4VQ4VO3!zx+!z/9!z#%!s[$!$2B'{f0f0O2O3!y,%!#p;$DO1O1!uM%!sQ/Q17fCO1!s,&!w=$!$2x/!#PT-!#CV2f0Q1;!#CN%4WQ1{fA!wm&XO!z{$Y!#CB44Y!#CB=4YQ4WO2S4Z!#CB%!zu2IfHfG!zu+FfEQ1u!zs1f=!zu%[O4S4\!#D#D4Z!#D#>4]!#D#6f!$33%4^!uD${!s+$yf0Q4YO2S4_!#h#34`!#C}-4^!#C}24Y!#C}74]fFO4S4aO1S4b!#C}&4bO1Q1n!s-$O3Q4aO2Q4[O2O1S4c!#C}24cO1S4dO1S4eQ4_O2Q4d!#C}7!sO%f!#C}'4dO1Q!sZ%!#B:0fO1!so%!#B:+!s9+4f!#B:&c!#C}6g!#C}GgO1Q4`!tb$g!#C}$hO3S4i!#C}4h!ti2i!s`$!ti0!s9+4i!ti'g!#C}B!#5B2!z30!#5B%FO2!z;$!#5B1C!#5B/DO4S4j!#5B1B!#5B1D!#5B&j!#5B$4X!s<+!#5#%!s4,!#D$%!#58%D!#58&>Q2;!sf$!{c%O4S4k!#gm+!#4P\4VQ4TQ!#=^$1\!#4;Uf0!u'$:!#4;2;!#4;6;!#45$!#um$;!#4;2!sY$!#4?@f0Q4R!#3~$l!#3~5l!#3~>l!#F^$m!#3}%!#;7-!#3@;m!#3@?n!$3R8!$Ai%4o!t_${!s+$y!~K$lO2S4p!#3B4q!#3B/o!#3B3l!#3B8nfGO4S4rO1S4s!#3B's!#3B%s!#3B$rO2Q4O!#3B$t!#3B3tO1S4uO1S4vQ4pO2Q4u!#3B8!sO$w!#3B+uO1Q!sZ%!}W1wO1!so%!}W,!s9+4w!}W't!#3B6x!#3BGxO1Q4q!tb$x!#3B$yO3S4z!#3B4!#R+2z!s`$!ti0!s9+4z!ti'x!#3BC4S!}0,l!~'1cQ!#Z&'1lQ!#@X,!#Z62Q1{fD!~E+G!sI,!{a5!zN%!s/&f1Q1{fE!#<q%{Q1;fHO1!yf3|Q1AO2Q!s-$!sB3}!|F6}!|F?}!t3&O2S4~!#=J8MfLfK!#=J'JfIQ1u!#SC$!#EG+O8O7S50O4!},F~!},?51!},54o!tv${!s+$!vO'!uM'!s-$!xB00S5!z>553!}<B}!}<851fJO4S54O1S55!}<'55!}<%!s8$3Q54O2Q50!}<$56!}<356O1S57O1S58Q52O2Q57!}<8!sO%9!}<+57O1Q!sZ%!{Q0!sI$!so$!{Q+!s9,59!{Q&56!}<65:!}<G5:O1Q53!tb$:!}<$5;O3S5<!}<45;!ti2<!s`$!ti0!s9+5<!ti':!#=XR!zA0!#=X%JO2!zI$!#=X1G!#=X/HO4S5=!#=X1F!#=X1H!#:H%!sO$1{Q!}0+!#=X$D!s4/Q1BfC!~9+H!#=X&BQ2;!sf$!{q%!#ZI$B2A2pB112B!#ZI,Q1{!sg-F!}0$5>!#Z5$4;Q4<f0!tO,!#XQ%!t`/!#Q',!#>T2!#VY_Q!#L,%GQ4HO3!#Sz1!#U,@!#UO,4M!#Sb>!#?D$!#SR/!#SI,Q1{!#S?&0O2Q4Nf4!#S$@f0!#6P?{fG!#6H$5?!#60$!s-$!#3v2@!#6045@!#60=5@Q1;fJ!w~%A!#608OfNfM!#60'!zy$u!#Sx$!#64+!#60$BO4S5C!#63D5A!#63?D!#6375@Q1{!s+$!v2'!uP'!s-$!#632E!#354F!#63@5@!#638DfLO4S5GO1S5H!#63'!$LM%!s8$3Q5GO2Q5B!#63$I!#633IO1S5JO1S5KQ5EO2Q5J!#638!sO$L!#63+JO1Q!sZ%!#4H0LO1!so%!#4H+!s9+5L!#4H&I!#636M!#63GMO1Q5F!tb$M!#63$NO3S5O!#634N!ti2O!s`$!ti0!s9+5O!ti'M!#63R!zD0!#63%LO2!zL$!#631I!#63/JO4S5P!#631H!#631J!#63&P!#63$5?!s<+Q1BfF!s4/Q1B!#@d%!s<,2ifDQ2;!sf$!{t%O4S5QO3fG!sK&f1f?O5!#Zf,B!#Zf,B!#6O%5>!#Zf%l!#BI%!~I%!#C21!#6;$!#[o$!#C23!t;$!$d%$5R!#C->f!uo$K!sS$!}83S!#3M5S!#3M>S!sr&O2S5T!#3M8PfOfN!#3M'MfLQ1ufK!#3O0!#3M$UO4S5V!#3MET!#3M?W!#3M8S!xN$S!#3M,!uP&!s-$!sk3X!#v335Y!#3MAS!#3M8WfMO4S5ZO1S5[!#3M'[!#3M%[!#3M$ZO2Q5U!#3M$\!#3M3\O1S5]O1S5^Q5XO2Q5]!#3M8!sO$_!#3M+]O1Q!sZ%!}b1_O1!so%!}b,!s9+5_!}b'\!#3M6`!#3MG`O1Q5Y!tb$`!#3M$aO3S5b!#3M4!$Wm1!sI$5Y!ti0!s9+5!$Wm&5`!#3MR!zD0!#3M%MO2!zL$!#3M1J!#3M/KO4S5c!#3M1I!#3M1K!#3M&c!#gP'H!#30'K!#3T&G!s4/!#3e%!sJ02ifEQ2;!sm$!{{%O4S5dO3i2C2A!#W`$C!#Bd/;fI!~T+eQ1dO3g01dDS5fQ1c!{f$!~v&!#>''gQ1dg01d`!s:'1O4!sw'dQ5gO!$Bx=!#3K$;fLO1Q22O2S5h!#32/!sA&1:O2S5i!#3/%!#34$!$AV$!~|5QfPfO!~|+NfMQ1ufL!~~1O8S5jO7S5kO4S5l!#3#=f0!~v>mO4S5n!~y6!u,'{!s0+!#B\'!uG,!s2,!s~3o!#X{35p!uz&q!#34;!vd'!#386mfNO4S5rO1S5!#Y&'5!#Y&%!s8$3Q5rO2Q5k!#38$!#Y&35tO1S5uO1S5vQ5oO2Q5!#Y&8!sO%!#Y&+5uO1Q!sZ%!}M1wO1!so%!}M,!s9+5!#Y&&5!#Y&65!#Y&G5xO1Q5p!tb$!#Y&$5yO3S5!#Y&45!#Y&1!sI$5!#Zm/!s9,5!#Y&&5x!#38R!zX0!#38%NO2!z`$!#381K!#38/LO4S5{!#381J!#381L!#38&{!#38'I!~l+L!#38&H!s4/!#3I%!sJ02ifFQ2;!sm$fE!#38&|!$6E'!~f/K!}Q+}!|?$!$&<024!$&<%5~!#?r%f!#dl%2f1O3S60O1S61!$%v%!sC+1f0O3S62O1!sn,!$&R$63!sn$!$&{%64Q6!sI-3f2O2S65!sI-g01eB!$&`%0!$&`8D1y!uN$Di2E1x!s1$ES66!uA&64pB112D!s+$ES67!#fb$!}k%!#Na&!#hR=!#~+sV!#Q0'a!#Q5+g01ec!#R6UVQ4TQ1\!sy&O6!#QVG7S68!up'8Q1Mf!y`$!x#%Q1:O3!%&5$!#QT67S69f0!#z>%MO!#Eh&!s2$fCO3!#FP$!s-&:!#9:'2;Q5!$a'&!$I97!#9:&M!#9:%!#97'f0!#9#/!#ED%!#9$4RfQfP!#9$'OfNQ1u!#YQ$!#9&+O8O7S6:O4S6;!~61!#8K6!uT${!s0+!#8K,MO!#8K+!s2%!#8816<!#8K36=!|t%6>!#8K>M!#8K9!uN+O4S6?O1S6!$Ac%IQ6@O1Q1n!s-$O3Q6?O2Q6:O2O1S6A!#8P26AO1S6BO1S6CQ6<O2Q6B!#8P7!sO%D!#8P'6BO1Q!sZ%!#6e/!sI$!so$!#6e'!s9,6D!#6e%6A!#8P56E!#8PF6EO1Q6=!tb$EO1O3S6FO3S6G!#8P36F!ti2G!s`$!ti0!s9+6G!ti'!#Up3O4S6H!#8S@!z'0!#8S%OO2!z3$!#8S1L!#8S/MO4S6I!#8S1K!#8S1M!#8S%!sO$!#8S$J!#8/'M!#8S&I!s4/!#8d%!sJ02ifGQ2;!sm$!{b%O4S6J!$Sn+H!}B8f0Q6;Q!ux4!s_23Q2CQ4=!uP$!u0&!s4&:!s/4=Q1@O1S6K!s7&6K!vB'O3!s$'S6L!#t,%3S6M!%/c$!$28/!}\+!|OG!$_]&I!%/`$n!s6$!|&2N!|&4NO1S6OO1S6P!z~&O!|&9!sO$Q!|&,OO1Q!sZ%!z?1Q!|&5!s9+6Q!z?'N!|&2001S6R!|&HR!|&,R!|&%SO3S6T!|&5S!ti2T!|&5!s9+6!$^^&6R!|&5!xw3!t2&!xy72f!#?x&1S6U!s;-m!#<o'=Q2!sD$V!wZ%W!sK+g01MfS6X!sh-YO1S6Z!sm/g01NDS6[Q6YO1Q!sk'\!yt7!v\,!ynRf0!zV,^!yX1_!yX4_O1S6`O1S6a!xT&`!yX9!sO$b!yX,`O1Q!sZ%!wm1b!yX5!s9+6!#RU&6_!yX7c!yXHc!yX,c!yX%dO3S6e!yX5d!ti2e!yX5!s9+6e!ti'c!yX:i2F1l!y]$F!y]$j!#H&9!#;N9NO4S6fO2fM!uY05jO1Q6]!#I~/jO1S6g!#5r$!#J%+jO!$?z%5!$[7%O7S6h!tV$!y6Ef0!xh2f!%F:$6i!ws&M!#4/&!xh3!sO'j!%#+&!sa+kQ!sd%!w'0!sW,l!xu2!s@,m!s@&T!#SR&!#my$!y#5n!y#Hn!y#,n!y#%oO3S6p!y#5!#Or1!sI$!y#2!s9+6p!y#'n!y#<G1d!y#$G!$g$%4oO2S6q!#W++4!tX$r!#W/6!#CR;!#Ic$N!#CQ'N!#CQ1N!#CQ,N!#CQ7s!#CQ4t!#a%,f0Q1tfSfRfQ!zxHPO4S6uO2S6vfO!wU+fL!#6@=NO1!s80m!t{'!#5H$!s@,!#6,$!sU$S6w!sZ26[Q!s:$!s[&!#5z3O3S6x!x=%fK!#sb$6y!x:%!#Q:%S6zQ1ufN!#G}0O8S6{!xL%S6|O7S6!$Z=/fOO1Q6sO2f!#<;56|!#5Y&!sM$!sT,!yp1|!si&!yp-!s9+6!%-6&6!$Z'66~!{[H~O1Q6t!{[$~!{[$70O3S71!{[470!ti1!sI$6t!ti/!s9,7!}E&Q6~!{[6!#E%1!yX6fPO2S72fO!#E+4M!#E+/NO4S73O3S74!#E//L!#E/1N!#E/%73!#E/$6y!s<+S75Q1BfJ!s7-6Q1BQ6z!s8-7Q2ifHQ2;!sh$S78fG!#E,%79!#VZ7!#M?&S7:Q2;Q66Q!#T,&!|z%Q68Q!#P^,!xr$!#P^%OO1fE!#P^>7:!#P^8!~i3!}W%TfSfR!}WHQO4S7;O2S7<f!yQ,fM!}W>O!}W7O!}W<!sU$S7=!}W5!s:$!}W>7>!}W&L!}G%7?!}W&!#J>$S7@Q1u!#ur$!}Y,O8S7A!#;''7B!{xG7B!yH%OO1Q2T!s5$O3S7CO3S7D!{|5C!{|2D!sd+!|$0!s=07!#P'&7B!|+E!x,6fQO2fP!|%5N!|%0OO4S7E!#N/1M!{~2O!{~'E!{~%7?!tu,1BfK!s4/Q7@!uQ-ifI!zJ$EO3fH!{r'F!#GG/h!vH-O2S7G!uR$!v[-3!u:/74Q6xQ6yQ76Q6zQ!|q&4S7HQ7G!{I62PQ1ug01YdS7I!x91f0O3S7JO1S7Kg01fGS7LQ!s6%M!xl,7J!x=3f0!z&%N!x<'!sY$O!ul+g01gfS7P!s?&Q!xL'!s4$R!sM/iHS7!t0%S7Tg01jhS7U!s6&VO8!xG5!}%$!{$%Q7>Q7?fKQ7@!{'%O7O2O4Q7FO3i2H1p!w%$HQ1K!~T4!#6K2!#6A2!#5|'6x!#5a$75Q76Q77!w5&S7WO7O4!#^R%!w647W!t156v!t1$fNfM!x-%fJQ6z!#;e%7XO7S7Y!u5%9O3e!x6;Q!x13Q7HO3S7ZO1Q7LQ!s-$!x#,Z!}>5HO!#8$%2Y!sF%!#7b&Q7P!s7&!wr%!sB1!ss&7U!s-$O8Q!t{02_!#9:1Q7XO3g01lKS7[!ui6fBO9O6!u[?!s+/!#4,3!t;2!sX56{!v-%!s-$2S!s-$S7\Q2Y!s1&]Q7P!sD%6zQ7!sG%Q7U!s-$O8S7^!vn&^!sf%!s-$6y!vB$!s9$[!s-%7!sA&7U!s-$O8S7_!s`&_O1Q6x!w,$!s9$P!s-%2[!s6&S!s-&U!s-$O8S7`O3S7aO3S7b!sj&b!tL&bO1S7c!sr$!s1$d!su$b!ws,b!ws3b!t%&b!t%%e!sw&e!sw&eO1Q1{Q7d!xm1e!to&e!to&e!sl&e!sl%f!sl&f!y{+7c!yv3!#}+%Y!sL%7P!sT&[!s6&S!s-&U!s-$!~?%!|667`!~&'!{s=!#:??!y826|O3S7gO3S7h!{z5g!#::1h!vl/!#::+!s=07h!#E'-!tw]2`Q6}!tw,2T!s5$O3S7iO3S7j!t|5i!t|2j!t|9!s=07j!t|7!#B`$!#LN&f0O6!#Az$Q4o!s3-!#MV:!#zB-6h!#X73hO1S7kO1S7l!#x;$7k!#X78!sO$mO!#X7&7kO1Q!sZ%!u^1m!#y?3!s9,7!%-w&6h!#IY57!#R6G7n!#y?'7!#R6$7oO3S7!#R647!ti3p!#y?3!s9,7!#R6&7!#R665|!wO$@!#X&72CQ6]!#\J&Q6fO2S7qfMQ5jO7O1g01O\S7r!|H,UQ6WQ6ZQ6\Q6f!$%W1MQ5jQ!#tvVg01mbS7s!sB6!#s}4g01nFS7t!#t&+1]Q!$vR'g01nf!sn57tO5S7uO6!$GO+!#u#?HQ4K!#uz+!#t}BS7v!un$!$-x%f!$x7$!#zH%<!${n$!%r2-@S7wf0fJf;O2!#Jy$!sM%Q6gO2eO=!#:U7!{x5!xA$g01Q8S7xQ5k!wv$RUS7y!s3'T5S7z!s3$Q2`!s-%7qQ2M!s9&T!s-$O7O1S7{!|l37{O1S7|O1S7}!{h&|!|l8!sO%~!|l,|O1Q!sZ%!{%1~!|l5!s9+7~!{%'{!|l680!|lG80!|l+80!|l$8!s'$2!|l481!ti1!sI$!|l1!s9,8!#K{$2Q80!|l<!wuJ2AQ7q!$/@&83!w9383O1S84O1S85!v5%84!w98!sO%6!w9+84O1Q!sZ%!uN16!w94!s9,86!uN'3!w977!w9H7!w9,7!w9%8O3S89!w958!ti29!w95!s9+8!$Xq&87!#5#<!$3n'6LO2g01UXS8:Q!#lB+!#=3$:Q1:Q6KQ6KO6!|fM!$4|86MO1S8;O!#{8$!s3$<Q1n!s1&=!#6?%!xN+>!xN4>O1S8?O1S8@!wJ&?!xN9!sO$A!xN,?O1Q!sZ%!vc1A!xN5!s9+8!%ZF&8>!xN7!#T0G8B!xN,!#T+$8CO3S8!#T+48!#T+1!sI$!xN2!s9+8!#S|&8B!|a=4Q6fO1S8Eg01VoS8FfNfDO2!x3c8!%$D%I!s0$Q1n!s8%!x&2G!x&4GO1S8HO1S8I!v~&H!x&9!sO$J!x&,HO1Q!sZ%!v?1J!x&5!s9+8J!v?'G!x&7K!x&HK!x&,K!x&%LO3S8M!x&5L!ti2M!x&5!s9+8M!ti'K!x&5S8N!x,'xQ5hQ2!&6P$oJQ5hO1!x%,!$0=&!$BB/;!$0295lQ8N!#it/1!t3&5i!#Ds,!$8W,!$EJ%!#E84!$1]0!wk$2O2!$Cn2J!#F,%!$O~55g!tc'!$[YFgO!$O2=8O!$O27!tN'{!s0+!#m?,!th+!s2+!s{3P!#m?38QQ!$OB?!v#'!$1g58OfLO4S8RO1S8S!|F+S!|F&S!|F$8RO!$[m'8T!|F4TO1S8UO1S8VQ8PO2Q8U!|F9!sO$W!|F,UO1Q!sZ%!z[1WO1!so%!z[,!s9+8!%\h&8T!|F7X!|FHXO1Q8Q!tb$X!|F%YO3S8!#X848Y!ti2Z!s`$!ti0!s9+8Z!ti'X!|F5!{D3QO3epB012C!#E+%5eQ2;O3!$d~%cQ5RQ!%53'!$@w,47!#EL&f1!%CF+S8[Q1<f0!$;h'cQ49!sO$S8\!$A'%8\Q1<f2f3!%C{,oj!%C{>!$@<$!$@7$!tV&8[!$@4-!$@1,A!$jE$<Q1A!s:&!$jE+!$@DS!#JGIQ!#JB1!%Ay%AO2S8]!$@L&7uO6S8^!%@eZa!$@gDKQ!t<+O7S8_!#KHIVQ4T!s`-!$kyH!$ks'!#KP,A!#4l$3S8`Q18f2!y2$!&Dg%S8a!sR$0f2Q1A!$F'&!$Ae4f0!&Gs+!#UD$!s/%f4fDO!t[%9i2I3A3'!s3$I!#6t$!s2%!t0%!#4`'AO3!#qT,A!#7S'S8bQ1d!{735~!$q-$6!td&Q6!{$'63!s@$!{H'cQ6!un'65!s@-g020J!$HH>!vW$>!s+$?!{,'c!um$!%Ku%!vc$!zt&!zr\!yyE!y0K8]Q4T!#QR-!y0P8`Q!xb'Q1Af2!xbI!$=7%!$GF$3fC!xb'!#uh31dQ8b!$Y\DA!$YX$8d!#<h0A!#wM$8e!#>G+S8f!$YW-!$Fp-!$X=8AQ1{!s+$!#;|'!s|%!s-%!#;a2gO2S8h!#6|0S8i!tV&jQ!#;z;A!$X+:OO4S8kO1S8l!#;v'lO!#;v$l!#;v$k!$6|+8m!#;v3mO1S8nO1S8oQ8gO2Q8n!#;v8!sO$p!#;v+nO1Q!sZ%!#:30pO1!so%!#:3+!s9+8!#\$&8m!#;v6q!#;vGqO1Q8i!tb$q!#;v$rO3S8s!#;v4!&3+1!sI$8i!ti0!s9+8s!ti'q!#;vC!$=d,!#3a$5i!#~$1!#~B$!#~$1NO!#~$+NO1fD!$O`?iO!%~/&8!&OQ'Q2;Q8d!$Oy?f0Q23Q!{,$!#D{%S8tO!$O`3!#t1/fQfPQ7AO7S8u!#y}2!zP$!zYG7;O1S8v!zD+v!zD&v!zD$7;O2Q8u!zD%w!zD4wO1S8xO1S8y!y@&x!zD9!sO$z!zD,xO1Q!sZ%!xY1z!zD5!s9+8!$]_&8w!zD7{!zDH{!zD,{!zD%|O3S8}!zD5|!ti2}!zD5!s9+8}!ti'{!zDD!#|a13Q!$Iy@!x2C!$Iu9!x#0~!x#4~O1S90O1S9!v{&90!x#9!sO$2!x#+90O1Q!sZ%!v<0!sI$!x#1!s9,9!#^Y'~!x#693!x#G93!x#+93!x#$94O3S95!x#494!ti25!x#4!s9,95!ti&93!#Va5!wq2!t2&!$0&:AO1S96!$0%0A!$Hx&97!$0$0!sS$8O1S99!$0#298!$0#'S9:!$IW59;!tZ+!yLP6^!y,09<!y,39<O1S9=O1S9>!x%&=!y,8!sO%?!y,,=O1Q!sZ%!wB1?!y,5!s9+9?!wB'<O!$CI49@!y,H@!y,,@!y,%AO3S9B!y,5A!ti2B!y,5!s9+9B!ti'@!y,?!$IE,!#y15!u2+7\Q9;!tJ+7]!$Hn16{O!$Hn%!$?B&O7S9CQ!$Hn=!xM-!$Hn-6i!w3&!$Hb6!$HV$!$HJ$!wn06l!wi/6m!s4&!$H2B9D!wgHD!wg,D!wg%EO3S9F!wg5!%1_1!sI$!wg2!s9+9F!wg'D!wg?GQ6qQ!$GlUAQ!#Cu39G!$G/3UfTfS!#u}-!$<V;RO4O2fQ!vL+fN!y$-fM!$:o$9H!u`%!$Eh&9IQ1u!$}L$!$;%+O8!uo%S9JO7S9K!$EU/Q!|i&fQ!}l59!#bJ'!sM$!sT,!w;1J!}g5!s9+9!#bM&9KO!#7n5L!x~HLO1Q9G!x~$L!x~%MO3S9N!x~5!&:E1!sI$9G!ti0!s9+9N!ti'L!x~6!x[0!w~8fR!wf$!$<O3O!$<O/PO4S9OO!$<O0N!$<O1P!|D$3Q!sO$1{Q9H!s<+Q1BfL!s4/Q9I!s5,2ifJQ2;!s_$!xW$7O4S9P!$EC7OO!$EC%9Q!#FA1P!#FA6Q!#FA,QO1fG!#FA>9Q!#FA+e!#FA/e!$E\NWfVfU!|+HTO4O2S9RfS!|/,P!|//O!{w&S!|/&!|?'TQ1u!$hn$!|3,!|/,UO7S9V!zSD!x%+AQ9UO3S9WO3S9X!zN5W!zN2X!vs'!zN,!s9+9X!zN'V!zNE!vH6fTO2fS!zN5Q!zN0RO4S9Y!zN2P!zN2R!zN'Y!zN&S!s<+Q1BfN!s4/Q9T!s5,2ifL!x~$YO3!vv$!zN$Z!#AI+!%`^&!yt$0!x|6!$>#9!w;,f0!x0&!u2+!#B;8f0!$J^0f0!$K55!$[k$!$U^3!s>'!$K1<Q9SfNQ9T!yU%S9[O3S9\O3S9]!$8v$!s-$!#6H+]!y25\!sn$!y/&]O!&%x$7P!sR%!y3&!s=+!si&7U!s-$!$91$!xr1!{r$9[!$91%!w:+3Q1!$GA$!$G{/!y$/QO4S9^!yN5PQ9^O3S9_!#5-'!$OH<Q!$OH6Q!$OH;!sU$S9`!wA5!s:$!$OH=9aQ1{fN!~'&b!~8&!sx%2S9c!#6,%!sD$dQ2ifK!zM$!u?$efJO8O4S9f!$JJ=Q7KQ7MQ!$IT$!$IL$!{A%!$I?$!$I7$!s8&TQ!$Hu&!wQ6!zcH!ss'!vZ4R!vZ<!sU$S9g!vZ6g!zqN!y>3!$JH9VfUfT!#3n1SO2S9hfR!yI/!y<'Q9a!w4$Q1{Q9b!w`-iQ!wc$Q9d!s;-jQ!w[%S9k!$Jp>9k!tY:!#8k9S!#8k$l!tq$fQfP!td$bfMQ9dfK!t?%mO7S9n!uz$!ui@!u_<!#>''!#68/Q!#68&^O3Q!uk%!u\+!#5c$o!$LOO9fO3S9p!#3Z%p!#3Z/!$=249f!#3Z-p!ta-Q7P!s7&!#3_$!sB1!ss&7U!s-$O8Q!v8&!t{%!$E$0QO1Q9mO3Q7[!vy6fE!$LJ$Af6!$LQfA!sT6!xA%!#Fa-O8S9q!vA&qO1!v;$!s-$Y!s-%7P!s-%9d!ua$q!ua&qO1O8S9r!s`&r!s`&rO1Q9b!s[$!s9$[!s-%7!sA&7U!s-$O8S9s!s`&s!#62'OQ9;O3S9t!tJ$s!tJ&s!sm&s!sm&s!sm&s!sm%uO3S9vO3S9w!sw&w!tY&wO1S9x!sr$!s1$y!su$w!x5,w!#>{&7!sT%!s}$w!s}%z!ss&z!ss&zO1!}L$y!sX&P!sA&[!s-%7!sI&7U!s-$O8S9!$PV%!s-$!~<&x!z03v!z0$2Y!sL%7P!sT&[!s6&S!s-&U!s-$!#6'$!|o2lfRQ9u!#4>&o!$LaaAQ2QQ9tQ2XQ9bQ2ZQ9dQ9!'-s&9|O3S9}O3S9~!|K5}O!#C30~O!#C33!s9+9!$>T&!uF:|!uF-S:0eQ:0eQ8e!$JxE8eQ9!$0TG9!%VK$Q2T!s1$O3S:!s'$!$?;4:!$?;1!sI$!uP1!s9,:2!#Np,!#E]39PO3!#rn$!$M?I!#\D-9C!#\+3CO1S:3O1S:4!#P?$:3O!#\+7!sO$5O!#\+&:3O1Q!sZ%!uQ15!#QC3!s9,:!#`H'C!#QC5:6!w<G:6!#WC':6!w<%7O3S:8!w<5!&pd1!sI$!#WC0!s9,:!#KI%Q:6!#WC69!$M?+!$oo32CQ9;!$M?+uO2S:9fOQ6{O7O1Q!$M:,96Q97Q99Q9:Q6u!sp1!sW$Q7vQ7wf0fLf=!$Iw17]!$IwB!#av11tQ7x!u#4fP!th&S::O1Q7yQ!s-%z!s-%2`!s-%:9Q2M!s9&T!s-$O7O1S:!&uR3:;O1S:<O1S:=!xS&!&uR8!sO%!&uR+:<O1Q!sZ%!wl1>!yW5!s9+:!&uR&:!&uR6:!&uRG:?!yW,!&uR$:@O3S:!&uR4:!&uR1!sI$!yW2!s9+:!$B2&:?!yW<!#fxL:9Q:!#y>$:B!w94BO1S:!}F$D!v5&C!w99!sO$E!w9,CO1Q!sZ%!uN1E!w95!s9+:E!uN'B!w97F!w9HF!w9,F!w9%GO3S:H!w95G!ti2H!w95!s9+:H!ti'F!}j=DQ1AQ6LO2Q8:Q1!&yK+!$IuJ!#r&@8;O2Q8<Q!$IY$uO2!w}+!%o|3:IO1S:JO1S:K!vy&!%o|8!sO%L!w},JO1Q!sZ%!v:1L!w}5!s9+:!%o|&:!%o|6:!%o|G:M!w},!%o|$:NO3S:!%o|4:!%o|1!sI$!w}2!s9+:!%o|&:M!|8=4Q6uO1S:PQ8FfPfF!$IT-!$,F&2;Q!#|^3::!#|DX:!&x#':!&x#%!s8$!xC2!&x#3:QO1S:RO1S:S!w?&!&x#8!sO%!&x#+:RO1Q!sZ%!vX1T!xC5!s9+:!%@G&:!&x#6:!&x#G:U!xC,!&x#$:VO3S:!&x#4:!&x#1!sI$!xC2!s9+:!$B=&:!&x#C!xQ&8d!#@L+!#@R%!$8E'LO!$Hr?!$2|-8e!$HZ58bO!$HZ%!%pfE8bO!$HZ=:X!$HZ'!$2TT:XfMO4S:YO1S:Z!yx+Z!yx&Z!yx$:YO!%ol':[!yx4[O1S:\O1S:]!xt&\!yx9!sO$^!yx,\O1Q!sZ%!x51^!yx5!s9+:^!x5'[!yx7_!yxH_!yx,_!yx%`O3S:a!yx5`!ti2a!yx5!s9+:a!ti'_!yxD5dO3ei2J2EA!yX$JpB012Cn0112<01!s\%f0!&FC%C!s+$<!sJ$B!sJ:!%z]$<!zH31!&SX-!&Fd$!&SD%:b!$PO4:b!$PK:!sC&!&T=&:c!z~&!&RcF:c!z~@d!$PZ7:bQ1{!s+$y!zg$bO2S:e!vw0!sd$f!$P0@:b!{^9dfFO4S:gO1S:h!{^+h!{^&h!{^%gO!&RZ':i!{^4iO1S:jO1S:kQ:eO2Q:j!{^9!sO$l!{^,jO1Q!sZ%!ys1lO1!so%!ys,!s9+:l!ys'i!{^7m!{^HmO1Q:f!tb$m!{^%nO3S:o!{^5n!ti2o!s`$!ti0!s9+:o!ti'm!{^D4kO3e!vb$:!yc+!#6E,3r!#6q-012=!{T:!&^s$<Q29!$Y<-7!s3/}!#7E:lf9Q!'O%$!#=,,1t!&[%$!#KM'>f=Q1u!'^z0f5O8O7S:pO4S:!&y}B=O1!s,&O2S:rQ1;f<!s2%sQ1{!tR&!}@%t!}@6!%Fa%!'Ew2:tQ:sO2S:u!}7&:!&yuB27Q:u!}7@v!}7524Q:!&yu%:w!t[${!s+$yQ:rQ:tO2S:!%qo0001S:y!}B/:w!}B4t!}B9vf>O4S:zO1S:{!}B+{!}B&{!}B%zO2Q:!&yu$:|!}B4|O1S:}O1S:~Q:xO2Q:}!}B9|O1S;0!}B,}O1Q!sZ%!{W0!sI$!so$!{W+!s9,;!'Jx%Q:|!}B6;1!}BG;1O1Q:yQ2T!s1$O3S;2O3S;3!}B4;!&H/1!sI$:!&{`/!s9,;3!ti&;1!}BC!}P2!#Ei/!{s2!#lE%>O2!{{$!#re1;!#s3/<O4S;4O!#y50:!#i{1!{o$O3Q!sO$!%e7$!'ES+!sC$Q!'Zy$!s4,Q1Bf7!sJ22if6Q2;!sm$!}R%O4S;5O3eQ16f=O1f3O6Q14f>O1f4!#Hn2lQ2Y!y&$pO1S;6O1S;7!'[:,4g01XH!sD&8O1O!'[I-;9!}1&!~a>6!zX$!se$:!~j$Q;:!~_$;;Q1;Q7IQ;6O1!s8%<Q1{Q;7Q;!$sD%S;=!~r5;=!~r9;=Q;<O2S;>!~rN;>!~r?;?!~r8;;!~r%;@!t[${!s+$yQ;;Q;=O2S;A!{t5B!~r/;@!~r3;=!~r8;?Q;8O4S;CO1S;!&bi%IQ;D!~s%!s8$3Q;C!~s,;E!~s3;EO1S;FO1S;GQ;AO2Q;F!~s8!sO%H!~s+;FO1Q!sZ%!}01HO1!so%!}0,!s9+;!#UB&;E!~s7I!~sHIO1Q;B!tb$I!~s%JO3S;K!~s5J!ti2K!s`$!ti0!s9+;K!ti'I!~sR;5O3S;LeQ;L!#[c%g01[AQ26Q2!w@$3!sI$ei2K3Hn!#fu$KpB!'vu+i2L3Hss!s3$Li2M3Hbw!s3$Mi2N2dt!s2$Ni2O2a!%\j$Oi2P4tou!s@%Pi2Q3t!+$?%Qi2R4a!sA'Ri2S4x!s4'Si2T5xdon!$hI$T!s+$2i2U2l!tK%Ui2V2t!s2%Vi2W5lastf!s5$Wi2X6statu!sE%Xi2Y3cfg!s3$Yo").
Qed.

(** Case CONTINUE. *)
Lemma dst_step_l0_cont :
  forall cfg status lastf ts ls xin xdone xout aout tin tout ad dt,
  ts_bw ts = bw_init ->
  ls_strstart ls = ls_blockstart ls ->
  65535 < zlen xin ->
  zlen xin + 5 <= aout ->
  dst_step Z_FINISH 32768
    (mkDSt cfg status lastf 1 ts ls
       (mkZStrm xin xdone xout aout tin tout ad dt))
  = (false, 0,
     mkDSt cfg status lastf 1 (set_bw bw_init ts) ls
       (mkZStrm (skipn (Z.to_nat 65535) xin)
                (xdone ++ map u8 (firstn (Z.to_nat 65535) xin))
                ((xout ++ zr_stored_hdr 0 65535)
                   ++ map u8 (firstn (Z.to_nat 65535) xin))
                (aout - 5 - 65535) (tin + 65535) (tout + 5 + 65535)
                (adler32_z ad false (map u8 (firstn (Z.to_nat 65535) xin)))
                dt)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZReproL0 ()) [] "#&\Zp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g001PS10Q1!s1$ng003Ig004fS11Q10O1Q!s-40!s%/g005FS12g005`S13g007=S14f9O1g008XS15O3Q12!sR%:8S16!sB&;[S17f9O1O3g01<oS18g00=\S19g00>:S1:Q!s%Lg00?DS1;O1!s$/S1<!s71!s;%=g00NRS1>!tL$2g00=@S1?g00CaS1@Q1>f:O1Q19!t#%>_S1AQ!t&%S1BO1S1CO2f7!s`$?iS1DQ13Q15!s+$2g00@GS1EQ1Eg00@gS1FQ10O2S1Gg00AGS1HO2S1IQ1FQ1Ig00BdS1Jf9g00CAS1KQ1@g00D>S1Lf0!tT&A!u[$AQ1B!u;,MO2!tp%!th+NO2S1O!td$E_S1PQ1GQ1HQ1P!t9$0g00F?S1Qg00F_S1RO4S1Sg00G=S1TfAf@f?!sw$;O1f>f=g00HZS1Uf<f;f:f9f8f7f6f5O8O7S1VO4S1W!u:+JYS1XQ1Jg00K7S1Yg00LSS1ZQ1Y!uF%N5S1[Q16f=O1Q17f=O1O2S1\Q1>f<!s2%]Q1[f9Q1OO2O2O2S1^!ur'!s%M!v$&_O1S1`!xi5!v\,a!vE$OlS1bQ1bQ1Xg00PIS1cQ1^Q1R!sD$PfS1dQ1cg00QDS1eQ1eO2S1fO1S1gO2Q1cQ1eg00RaO2S1hO2Q!sU$!sh$]O2S1iO1O2O2Q1WQ!wT7T@S1j!s4%Q1XQ1fQ1i!xC&;O1Q1Rn010!s#$20000S1kO4!sU$H!t4$!s^%cQ1\!u#$S1l!tH$[!s+$Y!s=$^O2S1mO2!so01S1n!sX$!sr'lg00T`S1og00VES1pg00WdS1qg00Y@S1rg00Z]S1sQ1^g00\?S1tQ14g00]^S1ug00J9S1v!~}&RQ1kf>O4S1wO1S1x!|p&_CS1yQ1xO1Q1L!s-$O3Q1wO2Q1VO2O1S1zg00`bS1{g00bAS1|Q1@Q17g00chS1}Q1zO1S1~O1S20Q1mO2Q1~!t%$eDS21g00feS22g00hES23!w%%hbS24g00j@S25!sh%26O1g00k^S27g00m>S28Q1~O1Q!s}%3O3g00n_S29Q1[g010DS2:Q26O1!tD$g011gS2;!{>$13LS2<!sC,Q26!z|%Q1zO2!w?0101S2=Q21Q22Q!tn$Q24g014oS2>!#6\&g015LS2?g016kS2@g018KS2AQ2!|F$nQ25!s1$O3S2BO3S2C!sZ$9iS2D!#7H'2?Q2BO3O3Q!u9$Q2:Q2C!se$O2Q!u/$Q2<!s9/C!u&&2=!u$3O4!yQ1!s41!{<5Q1jQ1RO4S2EQ!#3[2Q1qQ15f>O2f=Q1Ug020jS2!{r%21HQ1=O1S2Gf<O3!v>%f;g01^;S2H!#9b&1LOS2Ig021hS2J!va$!sV$O4S2K!s]'!sc&:g01:F!zN$=O2S2LO3Q!sK$1[!#3o%CO2!sB$Q1@f8!s0'Q1@f7!sB,g01^WS2Mf6Q1j!sf$!#5X$O4S2NO3i201bpB0120Q1D!tu$7f<!#;l%2Q!#84&Q1Jf9Q1K!t-$LQ15O1Q!#7g$NO2S2O!#3&%!sQ%XQ1J!}w$!#6<%Q1[f0!#62+2P!#62+2Q!uA%2!#62&2RQ1aO2Q!#5+&Q1cQ2R!~L&gO2Q!#4U,2RQ2QO2S2S!#4U=Q!#4P12S!#4P>2T!#4P72P!#4P$2U!t[$[!s+$YQ2PQ2!s=$V!#4P32W!#4P-2UQ1oQ1p!yX$rQ1s!sg$tQ14Q1uQ!#4$,2Tf>O4S2XO1S2YO1O2Q1yQ2Y!#3{$!s8$3Q2XO!#3{'2ZQ1{Q!#3q&Q1}Q2ZO1S2[O1S2\Q2VO2Q2[O2!}m2!}=$!sO$]O1Q27Q28Q2[O1Q!sZ%!}11!sI$V!}10!s9,]!}1'Z!#356^!tF4>!~D0@Q2AQ2^O1Q2W!tb$^!~y%_O3S2`O1Q!~t2_!ti2!sI$W!ti0!s9,`!ti'^!~tR!|#%11z!|#$1g01;^S2a!x{$!{i%R!{d/bO2!#DN$Q1CQ2b!#D<$8S2c!s9&!|Y5:f0O2!zj-SQ1TfBfAf@!#@O'?f>Q1Uf=!#@L0O8O7S2dO4S2e!|}>Q17f>!#@6$>!|v%fQ1>!}6'gQ1[!tQ%!}%%h!}%6h!}%:hQ2gO2S2!#>X&2e!}%F!#>S?2j!}%9f!}%&k!t[$[!s+$YQ2fQ2hO2S2l!}%20S2m!}%0k!}%4h!}%9jf?O4S2nO1S2o!}%+o!}%&o!}%%nO2Q2d!}%%p!}%4pO1S2qO1S2rQ2lO2Q2q!}%9!sO$s!}%,qO1Q!sZ%!{>1!sI$l!{>0!s9,s!{>'p!}%7t!}%HtO1Q2m!tb$t!}%%uO3S2v!}%5u!ti2!sI$m!ti0!s9,v!ti't!#<wZ!#<f$!{r0!#<f%?O2!{z$Q2!y:$2Gf=!#<W'<Q!#<R&Q2IQ!#<H'=!#<H$w!#<H1;Q!#<;$w!#<;':!#<;09!#<;-8!sB-2Mf7Q1j!sa$!}D%O4O3!#3,$Q2a!z:$f!~m&FQ1QQ1fO3Q2c!s4'F!~h3;!t'$S2x!~l3CfBfA!~l+@f?Q1Uf>!~n1!~l%yO4S2z!~lB?!~l%?!~`%{Q1>!~x'|Q1[!tU+}!~p%~!~p6~!|l&df0!|3%!~t-~Q2|O2S30!~t'z!~tAf0Q30!~s?31!~s9{!~s%32!t^$[!s+$YQ2{Q2~O2S33!#<v334!~s/32!~s4~!~s831f@O4S35O1S36!~s'36!~s%!s8$3Q35O2Q2y!~s$37!~s337O1S38O1S39Q33O2Q38!~s8!sO%:!~s+38O1Q!sZ%!}00!sI$!so$!}0+!s9,3:!}0&37!~s63;!~sG3;O1Q3!tb%;!~s$3<O3S3=!~s43<!ti2=!s`$!ti0!s9+3=!ti';!~sa!{y0!~s&@O2!|%$!~s,>!~s+=!~s9>!~s$3>!~s2<!~s%!s>$1[Q2}!~l+:!~l/9!~l18Q1j!sZ$!}D%!~l+0!~l'h!~l,jQ1h!~l,j!~l6<!}=%3?!~l3DfCfB!~l+Af@Q1Uf?!~n1!~l$3!zu$A!~lB@!~l%@!~`$3BQ1>!~x&3CQ1[!tU+D!~l$3E!~l53E!~l'Q1QO1O2!#@_$d!sB&3!se$F!~l&3A!#>bBQQ3F!~m@G!~m83B!~m&H!t_$[!s+$YQ3BQ3EO2S3I!~m5J!~m0H!~m33E!~m9GfAO4S3KO1S3L!~m+L!~m&L!~m%KO2Q3@!~m%M!~m4MO1S3NO1S3OQ3IO2Q3N!~m9!sO$P!~m,NO1Q!sZ%!}&1PO1!so%!}&,!s9+3P!}&'M!~m7Q!~mHQO1Q3J!tb$Q!~m%RO3S3S!~m5R!ti2S!s`$!ti0!s9+3S!ti'Q!~ma!{z0!~m&AO2!|&$!~m,?!~m+>!~m9?!~m%T!~m2=!~m&T!~m%3D!~m+;!~m/:!~m19!~m$TO3!}E%!~m/xQ1F!~s%f0O2S3U!~u&3?f0O3!~k'FQ1Jf>!s{$!s=%!#3#+f1!~t3GfFfE!~t+DfCQ1U!#Aq$!~z,!~t%VO4S3W!~tBC!~t%C!~h%XQ1>fB!s2%YQ1[f?!~t&Z!~t%[!~t6[!~t2Q1j!~u,[Q3YO2S3\!~u'W!~uF\!~u@]!~u9X!~u&^!t`$[!s+$YQ3XQ3[O2S3_!~u5`!~u0^!~u4[!~u9]fDO4S3aO1S3b!~u+b!~u&b!~u%aO2Q3!#T\$3c!~u4cO1S3dO1S3eQ3_O2Q3d!~u9!sO$f!~u,dO1Q!sZ%!}21fO1!so%!}2,!s9+3f!}2'c!~u7g!~uHgO1Q3`!tb$g!~u%hO3S3i!~u5h!ti2i!s`$!ti0!s9+3i!ti'g!~ua!{{0!~u&DO2!|'$!~u,B!~u+A!~u9B!~u%j!~u2@!~u&j!~u&Z!~u+>!~u/=!~u1<!~u$jO3!}F%O4O3i222A1pB1122f1!~Z,!s`%S3kQ1QO!tG$10g01<TS3l!sL,1!#<^$!sH$8f2f1O2pB1!{z$mQ18!sF'!sU'!sG$!sU$S3n!sO%Q3nQ18f3f2!sa'g01=K!s`%f1n20!w+'1!|{$000i231mpB0123i241n!s1$4S3o!v]&3m!uE$3!s+$4S3pf0f?Q1Cf1!tu%!#3G$p-!#vx'1KoS3qg01=kS3rg01`9S3sg01`eS3t!sI%aNS3u!s1%b7S3vQ3vg01bVS3wO1!}%$!sP$Q!sK$Q3vQ!s>$2S3x!s9'wO2S3y!#j5$1c5S3zO2Q1vQ3r!#l1$1!s0$g01>WS3{!sY${!t?%?SS3|Q10f2O2f2g01?5S3}!{F$O4f2Q!sC%!t<$~O4S40g01@1S4!#j%'@OS42g01A3S43!s;'A^S44g01B=S45Q45g01B]S46g01C=S47Q!sQ&Q44Q!sG$Q!sB%aS48!tf%DLS49!vc$_O2S4:g01DoS4;g01EVS4<!sA$CO2S4=O4g01F9S4>O7g01FYS4?Q45O1Q42!t77Q!tN9Q!tI'caS4@Q10Q!tO&!#wc%2S4AQ4=!w%$G;S4BQ4:O4Q4>O7S4CQ!tB^Q!uE&=O2S4DQ4;Q4A!t$+E!t$'g01GbS4F!sn7f4O6S4GO8O8O8g01H!sL-6O2S4Hg01Hhf0f2!#I'&Q!|K'g01IZf!xo$!|M$dg01J!#9^$Rf1O3O4S4Ii254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!|M$8i294__x2!s4$9i2:4__p!sB%:!|9+!~1$!#3Y%?Q1@!s3&f2O2S4JQ18Q1=!zc$5!~%%!s+2128!s+$9!s+$:f!#bn'!#?50IfHfG!#?5'FfEQ1U!#BD$!#?9+O8O7S4KO4S4L!#6x2!sf0!#6x%FO2!sn$!#6x+D!#6x'C!#6x8D!vu%M!#6x1B!#6x$!s>$!#ZS$A!{K&N!#7&'@!#7&-?!#7&0>Q1j!sd$!u;%O4S4OO3fAQ1>fDO1f1f9f:O6i2;7__arith!wu$;!s+$2i2<1H!s1$<!wb$!#6[&3kQ1j!#7N%!#3Y$!#3W&Q3~Q!~h&!{GHRO2S4Pg01JeS4Qg01KLS4R!|y-;O2S4SQ4SO3!{g&Q4HQ4I!z5%!z%%!yx%!yp%!s[$!#he$RQ1[f0f0O2O!#7D$8!#qG$CO1O1!u]%!sQ/Q17fB!#D;$BO1O2!#Qk%!sD%!#iC1!#Dz2f0Q1>!#Dr%4TQ1[f@!wm&UO!zm$V!#Df44V!#Df=4VQ4TO2S4W!#Df%!zt2HfGfF!zt+EfDQ1U!zr1f<!zt%XO4S4Y!#EKD4WO!#EK=4Z!#EK6f!x0'[!uD$!s+%Yf0Q4VO2S4\!#h|34]!#EI-4[!#EI24V!#EI74ZfEO4S4^O1S4_!#EI&4_!#EI$!s8$3Q4^O2Q4XO2O1S4`!#EI24`O1S4aO1S4bQ4\O2Q4a!#EI7!sO%c!#EI'4aO1Q!sZ%!#C^/!sI$!so$!#C^'!s9,4c!#C^%4`!#EI54d!#EIF4dO1Q4]!tb$dO1O3S4eO3S4f!#EI34e!ti2f!s`$!ti0!s9+4!#G4&4d!#EIB!#5A2!z30!#5A%EO2!z;$!#5A+C!#5A'B!#5A8C!#5A$g!#5A1A!#5A%g!#5A$4U!#57'?!#57->!#570=Q1j!sZ$!{V%O4S4h!#hj'!#4N^SQ4QQ!#>4%P!#4-Uf0!u#$R!#4-2>!#4-6>!#4$$!#vb$>!#4-2!sY$Q!#42?f0Q4N!#3q$i!#3q5i!#3q>if0O2S4j!#3p%!#;%-!#33;j!#33?!$4`9!$$`$S4l!t_$[!s+$Y!~>$iO2S4m!#354!$4`/4l!#353i!#358kfFO4S4oO1S4p!#35'p!#35%p!#35$oO2Q4K!#35$q!#353qO1S4rO1S4sQ4mO2Q4r!#358!sO$t!#35+rO1Q!sZ%!}J1tO1!so%!}J,!s9+4t!}J'q!#356u!#35GuO1Q4n!tb$u!#35$vO3S4w!#354v!ti2w!s`$!ti0!s9+4w!ti'u!#35C4O!}0,J!}w$!#;Z%Q1FQ!#[A'1JQ4N!#?f%!#[6&!#[M+Q1[fC!~A&>fF!sI,!{a5!yn%!s/&f1Q1[fD!#<d%xQ1>fGO1!yf3y!#3>$!s-$!sB3z!|F6z!|F?z!t3&O2S4{!#==8LfKfJ!#=='IfHQ1U!#TZ$!#E9+!#==$|O4!},F{!},@}!},54l!tv$[!s+$!vO'!uM'!s-$!xB00S4~!z>450!}<Bz!}<9}fIO4S51O1S52!}<'52!}<%!s8$3Q51O2Q4|!}<$53!}<353O1S54O1S55Q4~O2Q54!}<8!sO%6!}<+54O1Q!sZ%!{Q0!sI$!so$!{Q+!s9,5!$=[&53!}<657!}<G57O1Q50!tb$7!}<$58O3S59!}<458!ti29!s`$!ti0!s9+59!ti'7!#=KR!zA0!#=K%IO2!zI$!#=K+G!#=K'F!#=K8GO3O4S5:!#=K1E!#=K$!s>$1[Q4x!#=K'C!#=K-B!#=K0AQ1j!sZ$!{d%!#[`$=2A2pB112=!#[`,Q1[!sc+>fE!|{$5;!#[J$3oQ3pf0Q!~L+!#Yi%!s7,!#Yn,!#>G340!#>G+!#TOV!#Kk$:Q4=O3!#TO/!#UNC!#Up,GO8O8!#?7@!#S%$!#Ry4Q1[!#Ro&0O2Q4Jf4!#R_J!#6C7[fF!#6;$5<!wn%!s-$!#3i15=!#5{45=!#5{=5=Q1>fI!w~%>!#5{8NfMfL!#5{'!zl$U!#S]$!#6#+O8O7S5?O4S5@!#5~D5>!#5~>5A!#5~75=Q1[!s+$!v2'!uP'!s-$!#5~15B!#3$4C!#5~@5=!#5~75AfKO4S5DO1S5E!#5~'E!#5~%E!#5~$DO2Q5?!#5~$F!#5~3FO1S5GO1S5HQ5BO2Q5G!#5~8!sO$I!#5~+GO1Q!sZ%!#4;0IO1!so%!#4;+!s9+5I!#4;&F!#5~6J!#5~GJO1Q5C!tb$J!#5~$KO3S5L!#5~4K!ti2L!s`$!ti0!s9+5L!ti'J!#5~R!zD0!#5~%KO2!zL$!#5~+I!#5~'H!#5~8I!#5~$!#Zf2G!#5~%!#Zf%!|r'1@fE!#5~-D!#5~0CQ1j!sZ$!{g%O4S5NO3fF!|b&f1f>O5!#ZO,=!#ZJ,=!#6B%5;!#ZJ%J!#B/%!t>&!#Bp0!#6-$!sA$!#Bp4!t;$!sB-!#3L8f1Q1>fJ!sP$!}$3O!#3=5O!#3=>O!sr&O2S5P!#3=8OfNfM!#3='LfKQ1UfJ!#3?0!#3=$Q!#B:F5P!#3:?R!#3:8O!x<$O!#3:,!uM&!s-$!sk3S!#w&35T!#3:AO!#3:8RfLO4S5UO1S5V!#3:'V!#3:%V!#3:$UO2Q5Q!#3:$W!#3:3WO1S5XO1S5YQ5SO2Q5X!#3:8!sO$Z!#3:+XO1Q!sZ%!}O1ZO1!so%!}O,!s9+5Z!}O'W!#3:6[!#3:G[O1Q5T!tb$[!#3:$\O3S5]!#3:4!#ZJ1!sI$5T!ti0!s9+5!$NK&5[!#3:R!zA0!#3:%LO2!zI$!#3:+J!#3:'I!#3:8J!#3:$^!#3:1H!#3:%^!#fz'G!~}-1@fF!#3A-E!#3A0DQ1j!sa$!{k%!#BA$>2A!#W0$>!#BA/>fH!~>&S5_!#B:0!~0+!#B:&!s7+!#B:+!#YX2!#sT$!#s8$f1Q3~O4!#BI`AQ4;Q4D!#B>J!#p-'Q!#p%93O6!#BVI!#BP'8f!#qD$!#n4%1O2f3!#BM9!#BG9>fLO1!#5]4!s>'!#5a;!sG'!s,$O2S5`!#5e8QfPfO!#5e'!zV$U!#Is$!#5i+O8S5aO7S5bO4S5c!#5kE`!#5k?d!#5k7!u$'[!s0+!#E;'!uc/!s2'!s{3e!#[M35f!#5{@!sq'!#6#6dfNO4S5gO1S5h!#6#'h!#6#%h!#6#$gO2Q5b!#6#$i!#6#3iO1S5jO1S5kQ5eO2Q5j!#6#8!sO$l!#6#+jO1Q!sZ%!#4<0lO1!so%!#4<+!s9+5l!#4<&i!#6#6m!#6#GmO1Q5f!tb$m!#6#$nO3S5o!#6#4n!ti2o!s`$!ti0!s9+5o!ti'm!#6#R!z[0!#6#%NO2!zc$!#6#+L!#6#'K!#6#8L!#6#$p!#6#1J!#6#%p!#6#'I!#6#0H!#6#-G!#6#0FQ1j!sa$fE!#BB&qO3!yj&f1fBO4!#B@,>!#B@,>!#B@&_Q1jO3g01dD!zb$cQ1!#Le-r!|d$!uC$!$-L+c!$-+&!s`%]bS5s!#g_%2f1O3O1S5t!$-3%!s@+1f0O3O!#7a'c!$-a&jO!#4;%S5uQ5t!sF,3!#}Z$!sF+g01eB!$-l%0!$-l8?1y!uT$?i2@1x!s1$@!u4&5upB112?!s+$@f0!u]&JO1!uR$qQ3rQ3s!$,q&xg022G!$lV$30!s-&Q!xp$O2Q!$,r$Q!$,m8!#kl/!#9$V!$%i$S!#9$1g01ec!stYQ!st,O6!#91B!vM$8Q1=!$3V'0!#<0%g01\a!#9-4!#<W$KO1fAO2!z+%O3!z$%O4!x<'jQ5rO!$Lw=!#9]$!#TO$S5v!#9\0!#R$$S5w!#9Q%!#9V$f0!#9B8PfOfN!#9B'MfLQ1U!#9@0fD!#H%$x!#H%?f0!#93=y!#938=!}y$!#T4,!u2&!s-%!sk3zO2S5{!#G{2|!ud&}!#9%<!#T:9yfMO4S5~O1S6!$ZP%yQ6!sD$L!s-$O3Q5~O2Q5xO2O1S61!#8}261O1S6!sB$3Q5zO2Q62!#8}7!sO%4!#8}'62O1Q!sZ%!#7:/!sI$!so$!#7:'!s9,64!#7:%61!#8}565!#8}F65O1Q5|!tb$5O1O3S66O3S67!#8}366!ti27!s`$!ti0!s9+67!ti'5!#8}R!z>0!#8}%MO2!zF$!#8}+!$xI'fJ!#8}8KO3O4S68!#8}1I!#8}$!s>$!#8}$H!#8}0G!#8}-F!#8}0EQ1j!sa$!{h%!$Wa35wO!$Wa,5w!}hA!}]-f0!}Q0Q1!#w6&!#C--2E!{8&!{AU1RfNO4S69O1S6:!{A+:!{A&:!{A$69!#A@+6;!{A4;O1S6<O1S6=!z=&<!{A9!sO$>!{A,<O1Q!sZ%!yV1>!{A5!s9+6>!yV';!{A7?!{AH?!{A,?!{A%@O3S6A!{A5@!ti2A!{A5!s9+6A!ti'?!{A5S6B!{D25q!y;3v!y;0v!y;@f0!#7q,j!y;7S6C!#7j4RfQfP!#7j'!|^$UfM!#J00O8S6DO7S6E!#7m-!y{aOO4S6FO1S6G!y{+G!y{&G!y{%FO2Q6E!y{%H!y{4HO1S6IO1S6J!xw&I!y{9!sO$K!y{,IO1Q!sZ%!x81K!y{5!s9+6K!x8'H!y{7L!y{HL!y{,L!y{%MO3S6N!y{5M!ti2N!y{5!s9+6N!ti'L!#6>R!xj0!#6>%OO2S6!xu%!#6A+!tv$P!#5n%L!#6D8M!#6D$QO3S6R!#6G/K!#6G%Q!#6G'J!#mY$6S!#VL$6TQ1@fI!s3&U!#6P%!#6l$S6V!s>&WQ2MfGQ1j!sp$S6XfF!#HX%6Y!|G+!%Ad%rQ3q!tr$R!s/=9Q1<O1S6Z!s7&6Z!za'O3!s$'S6[!$,f%3S6\!%Ba$!|}$!{kT!$r7&y!%BU$L!s6$!{K2]!{K4]O1S6^O1S6_!zG&^!{K9!sO$`!{K,^O1Q!sZ%!y`1`!{K5!s9+6!%'Z&6]!{K7a!{KHa!{K,a!{K%bO3S6c!{K5b!ti2c!{K5!s9+6!$;/&6a!{K5Q!xn2!t2&!x^22!yv$1S6d!s7-K!wc$9Q1`O1S6e!wM%f!sG+g01Mf!s]&gO1S6h!sb/g01NDQ6gO1Q!sa'i!yY7j!ta+!ySRf0!z;'!y>1k!y>4kO1S6lO1S6m!x:&l!y>9!sO$n!y>,lO1Q!sZ%!wS1n!y>5!s9+6n!wS'k!y>2001S6o!y>Ho!y>,o!y>%pO3S6q!y>5p!ti2q!y>5!s9+6q!ti'o!y>:i2A1l!yC$A!yC$H!#Vv9Q69O2fM!u?05aO1Q6j!t\/5aO1S6r!#D'$!#X[+aO!$P`%5a!t_%O7S6s!t<$!xqEf0!xN2f0O1O1S6t!wF%!s7&!xN6!sO%!xJ&!s^'Q!s^%!vc0!sQ+!xR1!s=25!#O_&!#~{$!xY5!$9$G6u!xY,!$9$$6vO3S6!$9$46!$9$1!sI$!xY2!s9+6!$9$&6u!xY<B1d!xY$B!#B/%4l!#B/+QQ4lO!%+m7!wb4!#Q/&!#Wq$!#PV36x!#bV,f0Q1TfSfRfQ!yg2!#A93PO4O2S6yfO!vb+fL!yv$S6z!u|%fK!#;K%{!uy%!#]H%S6|Q1U!#z&$!#C/+O8!v0%S6}O7S6~!y\/fO!xD&fO!yO56}!yK'!sM$!sT,!wT1}!~r5!s9+6}!wT'~O!#92470!y?G70O1Q6xQ25!s1$O3S7!s'$2!y?471!ti1!sI$6x!ti/!s9,7!}7%2Q70!y?6!#AI1!x#6fPO2fO!#AF/NO!#Pa&M!#AC8NO3O4S73O!#Pa0L!#A@$!s>$1[Q6{!#PZ'J!#PZ'6|!#PS'HQ1j!sS$!xJ$7O4S74!#;0/E!v3-O2S75!uE$!|_-QQ1UQ6PQ!#Bp&fK!yv%76Q6SQ6UQ6VQ!#B#%4S77Q75!#4O<w!v>5!zz$!zG%Q6zQ6{fJQ6|!zJ&7S78Q21Q1Ug01YdS79!xd1f0O3S7:O1g01fGS7;Q7:O1!y9,!s4%D!sX2!vX%2:!sE%1!%M[$gfS7<!s8&!xl%!sC-iHS7=Q!t7&jhS7>!s3$O8Q78!y#674O3i2C1p!w-$CQ2a!v-4!#G`2!#GV&!w/-Q76!#Fo$6T!w,$W!w,&S7?O7O4!#45%!w-=!#Hi5Q6FO2S7@!#Na'!t2$SfIQ6V!#Nd%7AO7S7BQ21Q7?Q7B!#5o9e!tK?!se%1UQ!wv3Q77O3S7CO1Q7;Q!s-$!wr,C!}Z57!ws/C!wV&Q7<!s3&!wn%!s>,=!s3%7>!s-$O8!u5?2!%?e,=Q7AO3g023o!v36fCO9O6!w3P!w$&Q79!s+06D!uo%!s-$24!s-&:!s>&<!s-%6VQ7=!s9&>!s-$O8S7!s`&7!s`&!s-$6S!v%$!s9$!s-&7=!s-&>!s-$O8S7E!s`&!s-$6!vh$!s1$<!s-%2!s-&7=!s-&>!s-$O8S7FO7S7G!x9,!s+/!#6{3!vk/FO3S7HO3S7I!tK&I!u,&IO1S7J!tS$!s1$K!tV$I!x;,I!x;/I!t^&I!t^%L!ss&L!ss&!#xI%7K!y,,L!uH&L!uH&L!sh&L!sh%M!sh&M!z7+7J!z23H!#8f$:!sL%7<!sT&!s-&7=!s-&>!s-$O8Q7G!|1W!yI922!wi$9Q6SQ2;Q6VQ6D!#=#%7NO7S7O!#;KC!wN/NO3S7PO3S7Q!|j5P!#;F1Q!w@'!#;F+!s9+7Q!#;F&O!~nXO!#=RGO!u,%25!s1$O3S7RO3S7!%4>47!%4>1!sI$!u22!s9+7S!u2E4lf0O!#pg$<!#MxG6s!#MV3sO1S7TO1S7U!#@^$7T!#MV8!sO$VO!#H2&7TO1Q!sZ%!uK1V!#Ab3!s9,7V!#Ab&s!#Ab6W!w6HW!#G{'7W!w6%XO3S7Y!w65X!ti2Y!#G{3!s9,7Y!w6'W!w665q!yB$o!#MI8rQ6j!#Qf+9O2S7ZfMQ5aO7O1g01O\Q1RQ6dQ6fQ6hQ6iQ69!$,e1MQ5!%Zg$!$d|=!#x67g01mb!s?6!#wV4g01nFS7[!$eV,;Q4=!#w[%g01nf!sn57[O5O6!$2N+!#xU?=Q4B!#xU,8!$fGHFQ1Jf!%#@$!$B#%!%'d%2!#xP0fJf<!#xK&!sJ%Q6rO2eO=!#;,>!#V^1Tg01Q8Q5b!w_$RU!s0'T5!s0$Q2A!s-%7ZQ1}!s9&!sA%O7O1S7\!|O37\O1S7]O1S7^!{K&]!|O8!sO%_!|O,]O1Q!sZ%!zd1_!|O5!s9+7_!zd'\!|O7`!|OH`!|O,`!|O%aO3S7b!|O5a!ti2b!|O5!s9+7b!ti'`!|O=!#[LK7Z!#pt&7!%:;37cO1S7dO1S7e!v5&!%:;8!sO%!%:;+7dO1Q!sZ%!uN1f!w95!s9+7!$r,&7!%:;67!%:;G7g!w9,!%:;$7hO3S7!%:;47!%:;1!sI$!w92!s9+7!%:;&7g!w9=sQ1=Q6[O2g01UX!#~c$!s%&6ZQ6ZO6!|MN!#oG36\!#o&'\O!#o&$\!#v#37j!x14jO1S7kO1S7l!w,&k!x19!sO$m!x1,kO1Q!sZ%!vF1m!x15!s9+7m!vF'j!x17n!x1Hn!x1,n!x1%oO3S7p!x15o!ti2p!x15!s9+7p!ti'n!x1<6:g025GfNfDO2!ws,!$-S'jQ6C!#{M$!#vW7eQ5v!#>f,5w!#>s-!$6H&JO!$lv$!#?41!#|u5Q5w!$A~55r!#|{&!$\+FrO!$A'=7q!$-v'!#v^T7qfKO4S7rO1S7s!zZ'7s!zZ%!s8$3Q7rO!$[2'7t!zZ4tO1S7uO1S7v!yV&u!zZ9!sO$w!zZ,uO1Q!sZ%!xo1w!zZ5!s9+7!#`[&7t!zZ7x!zZHx!zZ,x!zZ%yO3S7z!zZ5y!ti2z!zZ5!s9+7z!ti'x!zZ5!z#3NO3e!$=K$n0112001!sP%f0!$|y%!$=o$0!sJ$=!sJ:!$YU$!%2%@!$}B$!%1m%7{!$Ig47{!$Ic=7{Q!%2f'7|!zr&!%14F7|!zr@!$rx87{Q1[!s+$Y!z[${O2S7!$r^0000S8!$r^A7{!{R9}fEO4S81O1S8!$r^'8!$r^%!s8$3Q81O!%1''8!$r^383O1S84O1S85Q7~O2Q8!$r^8!sO%!$r^+84O1Q!sZ%!yg0!sI$7!$r^/!s9,8!$r^&8!$r^68!$r^G87O1Q80!tb$!$r^$88O3S8!$r^48!$r^1!sI$8!$r^/!s9,8!$r^&8!$r^D4hO3e!vb$R!yc+!#69,3X!s3,!{T$2!{T:2!{T'h!#6w-f!s3-2b!#79:Jf8Q!&-^$!zw+SQ1T!%9R$!#Jt'=f<Q1U!&>f0f4O8O7S8:O4S8;!|s:!%Yr&<O1!s,&O2S8<Q1>f!%G~$8=Q1[!tR&!}@$8>!}@58>!{>&!%}E18>Q8=O2S8?!}7&8;!}7CfQ8?!}7?8@!%/878<!$@7$8A!t[$[!s+$YQ8<Q8>O2S8!#_O0001S8!$mz/8A!}B38>!}B88@f=O4S8DO1S8!$mz'8!$mz%!s8$3Q8DO2Q8:!}B%!$mz38FO1S8GO1S8HQ8BO2Q8!$mz8!sO%!$mz+8GO1Q!sZ%!{W1IO1!so%!{W,!s9+8!$mz&8!$mz68!$mzG8JO1Q8C!tb$!$mz$8KO3S8L!}B5!$mz1!sI$8!#y0/!s9,8!$mz&8!$mzC!}P2!#F?/!{s2!#o9%=O2!{{$!#o9+;O!#o9&:!#o98;O3O4S8!$n029!#o9$8!%Ip+8!$@t07!#o@'1@f6!$@t05Q1j!sa$!}E%O4S8NO3eQ16f<O1f2O6Q14f=O1f3!#Cx2JQ2:!w9$:O1S8OO1S8P!&:b,4g01XH!sD&QO1O!&:q-8R!||&!~T>6!zK$!se$S!~]$Q8S!~R%TQ1>Q79Q8O!%X2$S8U!|b$PQ8R!~e'!%Gn58V!~e:VQ8UO2S8W!~eO!%G+?8X!~e9!$ls$S8Y!t[$[!s+$YQ8TQ8VO2S8Z!{g5[!~e0Y!~e4!%G-88XQ8QO4S8\O1S8]!~f+]!~f&]!~f%\!~f-^!~f4^O1S8_O1S8`Q8ZO2Q8_!~f9!sO$a!~f,_O1Q!sZ%!|{1aO1!so%!|{,!s9+8!$',%Q8^!~f7b!~fHbO1Q8[!tb$b!~f%cO3S8d!~f5c!ti2d!s`$!ti0!s9+8d!ti'b!~fR8NO3S8eeQ8e!#Vs%g01[AQ1eQ1aQ8:O3!sI$ei2D2HapB012Di2E4Hle!%au$Ei2F3Hss!s3$Fi2G3Hbw!s3$Gi2H2dt!s2$Hi2I2a!$&G$Ii2J4tou!s@%Ji2K3ti!ss%Ki2L4a!sA'Li2M4x!s4'Mi2N5xdon!#Gc$Ni2O3x!s^&Oi2P2l!tR%Pi2Q2t!s2%Qi2R5lastf!s5$Ri2S6statu!sE%Si2T3cfg!s3$To").
Qed.

(* ==========================================================================
   4.  The loop: every trip returns the bit writer to empty, never moves
       [strstart]/[blockstart], and appends one block; induction over
       65535-byte chunks.
   ========================================================================== *)

Lemma set_bw_collapse : forall a b ts, set_bw a (set_bw b ts) = set_bw a ts.
Proof. reflexivity. Qed.

Lemma ts_bw_set_bw : forall b ts, ts_bw (set_bw b ts) = b.
Proof. reflexivity. Qed.

Lemma ad_wf_map_u8 : forall c, ad_wf false (map u8 c).
Proof.
  intro c. split; [|discriminate].
  intros b Hb. apply in_map_iff in Hb. destruct Hb as [v [<- _]].
  unfold u8. apply Z.mod_pos_bound. lia.
Qed.

(** One direct-copy chunk, in [GtAdlerLoop]'s invariant: the adler field
    and the consumed-bytes record advance together. *)
Lemma track_chunk : forall A (c : list Z) st st',
  AdWf A ->
  zs_adler st' = adler32_z (zs_adler st) false (map u8 c) ->
  zs_done st' = zs_done st ++ map u8 c ->
  AdlerTracksDone A st -> AdlerTracksDone A st'.
Proof.
  intros A c st st' HA Had Hdn [Hav [Hwf Heq]].
  split; [|split].
  - rewrite Had. apply adval_step; [exact Hav|apply ad_wf_map_u8].
  - rewrite Hdn. apply ad_wf_app; [exact Hwf|apply ad_wf_map_u8].
  - rewrite Had, Hdn, Heq.
    apply adler32_z_chunk; [exact HA|exact Hwf|apply ad_wf_map_u8].
Qed.

Lemma dst_loop_l0 :
  forall fuel (xin : list Z) cfg status lastf ts ls xdone xout aout tin tout ad dt,
  ts_bw ts = bw_init ->
  ls_strstart ls = ls_blockstart ls ->
  zlen xin + 5 * zr_nblocks xin <= aout ->
  (zr_body_fuel xin <= fuel)%nat ->
  exists st',
    dst_loop fuel Z_FINISH 32768
      (mkDSt cfg status lastf 1 ts ls
         (mkZStrm xin xdone xout aout tin tout ad dt))
    = (1, mkDSt cfg status lastf 1 (set_bw bw_init ts) ls st')
    /\ zs_in st' = []
    /\ zs_done st' = xdone ++ map u8 xin
    /\ zs_out st' = xout ++ zr_stored_body (zr_body_fuel xin) xin
    /\ zs_availout st' = aout - (5 * zr_nblocks xin + zlen xin)
    /\ zs_datatype st' = dt
    /\ (forall A, AdWf A ->
          AdlerTracksDone A (mkZStrm xin xdone xout aout tin tout ad dt) ->
          AdlerTracksDone A st').
Proof.
  induction fuel as [|fuel IH];
    intros xin cfg status lastf ts ls xdone xout aout tin tout ad dt
           Hbw Hss Ha Hf.
  - unfold zr_body_fuel in Hf. lia.
  - pose proof (zlen_nonneg xin) as Hxn.
    destruct (Z.leb (zlen xin) 65535) eqn:E65b.
    + apply Z.leb_le in E65b as E65.
      pose proof (nblocks_one xin E65) as Hnb.
      destruct (Z.eqb (zlen xin) 0) eqn:E0b.
      * (* the empty final block *)
        apply Z.eqb_eq in E0b.
        assert (Exin : xin = [])
          by (destruct xin; [reflexivity|unfold zlen in E0b; cbn in E0b; lia]).
        subst xin.
        assert (Ha5 : 5 <= aout).
        { replace (zlen (@nil Z)) with 0 in Ha by reflexivity.
          replace (zr_nblocks (@nil Z)) with 1 in Ha by reflexivity. lia. }
        cbn [dst_loop].
        rewrite (dst_step_l0_empty cfg status lastf ts ls xdone xout aout
                   tin tout ad dt Hbw Hss Ha5).
        cbn [Z.eqb].
        eexists. split; [reflexivity|].
        cbn [zs_in zs_done zs_out zs_availout zs_datatype].
        split; [reflexivity|].
        split; [now rewrite app_nil_r|].
        split.
        { replace (zr_stored_body (zr_body_fuel []) [])
            with (zr_stored_hdr 1 0) by (vm_compute; reflexivity).
          reflexivity. }
        split.
        { replace (5 * zr_nblocks [] + zlen []) with 5
            by (vm_compute; reflexivity). reflexivity. }
        split; [reflexivity|].
        intros A HA Ht. exact Ht.
      * (* the nonempty final block *)
        apply Z.eqb_neq in E0b.
        assert (Hfin : 0 < zlen xin <= 65535) by lia.
        assert (Ha5 : zlen xin + 5 <= aout) by lia.
        cbn [dst_loop].
        rewrite (dst_step_l0_final cfg status lastf ts ls xin xdone xout aout
                   tin tout ad dt Hbw Hss Hfin Ha5).
        cbn [Z.eqb].
        eexists. split; [reflexivity|].
        cbn [zs_in zs_done zs_out zs_availout zs_datatype].
        split; [reflexivity|].
        split; [reflexivity|].
        split.
        { unfold zr_body_fuel. cbn [zr_stored_body].
          rewrite E65b. rewrite <- app_assoc. reflexivity. }
        split; [lia|].
        split; [reflexivity|].
        intros A HA Ht.
        eapply (track_chunk A xin); [exact HA| | |exact Ht]; reflexivity.
    + (* a full non-final block, then the tail by induction *)
      apply Z.leb_gt in E65b as E65.
      pose proof (nblocks_pos (skipn (Z.to_nat 65535) xin)) as Hnbp.
      pose proof (nblocks_step xin E65) as Hnbs.
      pose proof (zlen_skipn_65535 xin E65) as Hzs.
      pose proof (body_fuel_step xin E65) as Hbfs.
      assert (Ha5 : zlen xin + 5 <= aout)
        by (pose proof (nblocks_pos xin); lia).
      cbn [dst_loop].
      rewrite (dst_step_l0_cont cfg status lastf ts ls xin xdone xout aout
                 tin tout ad dt Hbw Hss E65 Ha5).
      cbn [Z.eqb].
      destruct (IH (skipn (Z.to_nat 65535) xin) cfg status lastf
                  (set_bw bw_init ts) ls
                  (xdone ++ map u8 (firstn (Z.to_nat 65535) xin))
                  ((xout ++ zr_stored_hdr 0 65535)
                     ++ map u8 (firstn (Z.to_nat 65535) xin))
                  (aout - 5 - 65535) (tin + 65535) (tout + 5 + 65535)
                  (adler32_z ad false (map u8 (firstn (Z.to_nat 65535) xin)))
                  dt (ts_bw_set_bw _ _) Hss ltac:(lia) ltac:(lia))
        as [st' [Heq [Hin [Hdn [Hout [Hav [Hdt Htr]]]]]]].
      rewrite set_bw_collapse in Heq.
      exists st'. split; [exact Heq|].
      split; [exact Hin|].
      split.
      { rewrite Hdn. rewrite <- app_assoc, <- map_app, firstn_skipn.
        reflexivity. }
      split.
      { rewrite Hout. rewrite Hbfs. cbn [zr_stored_body]. rewrite E65b.
        rewrite <- !app_assoc. reflexivity. }
      split; [lia|].
      split; [exact Hdt|].
      intros A HA Ht.
      apply Htr; [exact HA|].
      eapply (track_chunk A (firstn (Z.to_nat 65535) xin));
        [exact HA| | |exact Ht]; reflexivity.
Qed.

