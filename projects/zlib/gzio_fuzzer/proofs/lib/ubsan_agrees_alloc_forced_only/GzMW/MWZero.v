(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWZero — gz_zero and a pending seek on the instance

    [GzWrite.gz_zero g] (1.4: no length; it compresses the pending skip's zeros, gz_init first when nothing is
    allocated), its loop [gz_zero_loop], and [gz_seek_pending] (a pending skip's zeros, before a write, a flush or a
    close).  1.4's loop hands gz_comp [min(skip, size)] zeros, then counts the zeros it consumed (all of them: gz_comp
    leaves avail_in = 0) in x.pos and takes them off the skip (the ghost seek follows, set_skip14).
    - [mw_gz_zero]: over own_g of the handle's blocks, with [wc_ok], the position's room for the skip and the cap
      [flen + obound g <= C] ([obound] already counts the skip's zeros), nothing reaches [unr]; the result is 0 (no
      input pending, x.pos grown by the skip, no skip left) or -1 (gz_init failed, nothing moved), [wc_ok] again, and
      the file plus [obound] of the result under the cap.
    - [mw_seek_pending]: the same when a skip is pending, else nothing; x.pos plus the pending skip does not grow.
    Each round's zeros are counted twice for a moment (as input and as skip): gz_comp gets the cap [C + DW * k],
    whose writes stay below [C] ([MWCompTop.mw_gz_comp_sk]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWFrame MWMove MWLoops MWError MWInit MWComp MWCompTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWZero () := KReplay.lz_vm "##~3I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00C!s~i6GzInst4GzSt4gptrI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z!tdl4GzMW9MWCompTop5wc_ok!th25Logic3and!tc/!sA-2eq!t_l!wE,6g_mode!s~t8GZ_WRITE!t$m;GzContracts5gz_ok!t&y8fresh!t,|6msg!t'}out!t'm!zv4z!t&r6!t&%9src_room0!}e=bool!#3,w9fd_rangeb!{kt4g_fdK!uIA1!~K9or!~KysizeK!#5J>1!tDwwant!s~t5s_ain!vCxtrm!x{uzle!t|vb_data!zyw!vzv7set_inb!#4Nx6obound!t'kSpec4Prog4bptr!s|j3GzM7MHandle4hblk!~}<6option!}Gl!#6o&Zero5wkeep!}Hux_pos!s}t3g_xK!#Ad;1C56Stdlib6ZArith6BinInt1Z2l!#@ft6x_have!tB>t!sB<3pow!#6z?2!sD=8positive!sKI3!sKG!#89ux_nex!ux>mul!sC=op!zQn!#AL-7POS_MAX!uft8g_direc!#:{ug_how!#7#tg_star!t~xeof!ygug_past!u~wlevel!t#t:g_strategy!u'wreset!w+wskip!s~xeek!~P=eqb!zHxrr!uBus_nou!wBvs_aoutC!#:~7no!{avGZ_READ!t#m5GzRel8out_live!x@wout!#M>+5Lists7ListDef6Forall00C!#B$:3s!#DCk!#4H1th!~Cwagain!y#88eq_ind_r!|a34Znat5Nat2Z9is_nonneg!}-<6of_na!#==<>pow_po!sn'!#QX74True00!sj<:pow!sf&K!#]e:1!#UE;:comparison!t2>7!sL%e!#Si<list01I4!sg&9micromega:ZM!s1';!s|%!x'$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Xz<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!#N\C2!wk<8B!sl&C!z<@CZ!sT$Checker_sound!sXA=!sX0C!zP<4find!vmI5!vmE7!#L$=N02!|E@3!sD@!y+F!tnF6!~cB!tp7!~c;2!vTD5Psatz06!sOK!zK=3nat!sEC1!t5K4!vF>3Pol01!#Q6?3!vBN!|MG7!z<I!#d185False!#d4vin_of!#Krj4GzMW7MWLoops8!#i?&!#=T75proj1!sA89!uc$_i!#@7k!#\V-9hblk_same!#IXxlfI!#5}B!x4u5b_ptr!#Cz<fst!sC<:!td%_map!#<3<prod!u-wg_msg!xTv4zblk!t}t3s_z".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** What a write call keeps of the handle besides x.pos (gz_comp's [comp_keep] without it). *)
Definition wkeep {ptr DS IS : Type} (g g' : gzst ptr DS IS) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_want g' = g_want g /\ g_direct g' = g_direct g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g /\ (g_size g <> 0 -> g_size g' = g_size g).

Lemma wkeep_refl : forall {ptr DS IS : Type} (g : gzst ptr DS IS), wkeep g g.
Proof. intros. repeat split; auto. Qed.

Lemma wkeep_trans : forall {ptr DS IS : Type} (g1 g2 g3 : gzst ptr DS IS), wkeep g1 g2 -> wkeep g2 g3 -> wkeep g1 g3.
Proof.
  intros ptr DS IS g1 g2 g3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11)
         (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  repeat split; try congruence. intros E. rewrite B11, A11; [reflexivity | exact E | rewrite A11; exact E].
Qed.

Lemma wkeep_comp : forall {DS IS : Type} (g g' : gzst gptr DS IS), comp_keep g g' -> wkeep g g'.
Proof.
  intros DS IS g g' (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12). repeat split; auto.
Qed.

Lemma zlen_zrep : forall k c, 0 <= k -> zlen (zrep k c) = k.
Proof. intros k c Hk. unfold zlen, zrep. rewrite repeat_length. lia. Qed.

Lemma skp_law : forall {DS IS : Type} (g : gzst gptr DS IS), gz_ok g -> skp g = g_skip g.
Proof.
  intros DS IS g Hok. unfold skp.
  destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & Hse & _).
  rewrite Hse. destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn; [lia | reflexivity].
Qed.

Section Zero.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).
Local Notation dblk := (dblk dblocks).

Variable dsinv : DS -> Prop.
Variable dlive : DS -> bool.
Variable dbud : DS -> Z.
Variable DK : Z.
Hypothesis DK_pos : 1 <= DK.
Variable FK : Z.
Hypothesis FK_rng : 0 <= FK <= 5.
Hypothesis HDEF : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> defl_post dblocks dsinv dlive dbud DK FK d inb ao fl (d_deflate d inb ao fl).
Hypothesis HQUIET : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := d_deflate d inb ao fl in 0 < zlen outb < ao -> quiet d_deflate d1 fl.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable HB0 : Z.
Variable DW : Z.
Hypothesis HB0_nn : 0 <= HB0.
Hypothesis DW_ge : 3 * (HB0 + DK) <= DW.
Hypothesis HRESET : forall d, dsinv d ->
  dsinv (d_reset d) /\ dlive (d_reset d) = true /\ 0 <= dbud (d_reset d) <= HB0 /\ dblk (d_reset d) = dblk d.
Hypothesis DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (d_init2 lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk d ++ X) s mo /\ (dsinv d /\ dlive d = true /\ 0 <= dbud d <= HB0)
                  | inr _ => own_g X s mo
                  end) /\ R s).

Local Notation obound := (obound dbud HB0 DW).
Local Notation wc_ok := (wc_ok dsinv dlive dbud).
Local Notation comp_post := (comp_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation init_post := (init_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation rsv := (rsv HB0).
Local Notation mw_gz_comp :=
  (mw_gz_comp dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
              i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge HRESET DINIT).
Local Notation mw_gz_comp_sk :=
  (mw_gz_comp_sk dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                 i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge HRESET
                 DINIT).
Local Notation mw_init_step :=
  (mw_init_step dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud HB0 DW DINIT).

Lemma DW_pos : 1 <= DW.
Proof. lia. Qed.

(** What gz_zero keeps of the handle (1.4: it clears the skip, so [wkeep] without the skip and the seek). *)
Definition skeep (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_want g' = g_want g /\ g_direct g' = g_direct g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g
  /\ (g_size g <> 0 -> g_size g' = g_size g).

Lemma zkeep_refl : forall g, skeep g g.
Proof. intros g. repeat split; auto. Qed.

Lemma zkeep_trans : forall g1 g2 g3, skeep g1 g2 -> skeep g2 g3 -> skeep g1 g3.
Proof.
  intros g1 g2 g3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  repeat split; try congruence. intros E. rewrite B9, A9; [reflexivity | exact E | rewrite A9; exact E].
Qed.

Lemma zkeep_w : forall g g', wkeep g g' -> skeep g g'.
Proof. intros g g' (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11). repeat split; auto. Qed.

(** gz_zero's post (and its loop's): [wc_ok] and the cap, 0 or -1, no input pending; on 0, x.pos grown by the skip
    and no skip left; x.pos plus the pending skip never grows. *)
Definition zero_post (Y : list bptr) (g : G) (s0 : GSt) (C : Z) (r : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ skeep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ (snd r = 0 \/ snd r = -1) /\ s_ain (g_strm (fst r)) = 0
  /\ (snd r = 0 -> x_pos (g_x (fst r)) = x_pos (g_x g) + skp g /\ g_skip (fst r) = 0 /\ g_seek (fst r) = 0)
  /\ x_pos (g_x g) <= x_pos (g_x (fst r)) /\ x_pos (g_x (fst r)) + skp (fst r) <= x_pos (g_x g) + skp g
  /\ wmove (g_fd g) s0 s.

(** [in]'s bytes replaced by as many (the first round's zeros). *)
Lemma wc_set_inb : forall (g : G) bs, wc_ok g -> s_ain (g_strm g) = 0 -> zlen bs = zlen (b_data (g_in g)) ->
  wc_ok (set_inb bs g) /\ obound (set_inb bs g) = obound g /\ hblk (Some (set_inb bs g)) = hblk (Some g)
  /\ wkeep g (set_inb bs g) /\ x_pos (g_x (set_inb bs g)) = x_pos (g_x g) /\ s_ain (g_strm (set_inb bs g)) = 0
  /\ g_size (set_inb bs g) = g_size g.
Proof.
  ltac2:(KReplay.run1z (kr_t_MWZero ()) [] "#6oVp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2g0000g001HS10p,2DSp,2ISO3S11g002`S12g003@S13O1g003^S14!sO,p,5dsinvp,5dlivep,4dbudf1O6g005:S15g005US16Q13g005oS17Q!t:/f2O4g007GS18O3Q!sW$8aS19!sL4!sB%:=S1:!sB:;\S1;!sB:=9S1<!sB:>VS1=!uLE2O6!sV%@2S1>!so03Q15Q16g00AOS1?g00AoS1@g00CLS1A!tF4!vk$DbS1BO3g00EBS1CQ!vC'E\S1D!sY4S1Eg00G4S1FO3!sR%Q!s9%RS1G!t053O2!s$1!t-+HjS1H!sT,g00JAS1I!si13O4O3Q!t:,g00KYS1JQ13f3O2Q!s0$g00LoS1KQ10g00NGS1L!sl14O4!tK$!v>%!yPEg00O]S1M!sl2f5O5S1N!wF$!t]+Q6S1O!sx/!sh$p,3HB!sc$WQ!sX%!sJ@f5O6!x+'Q!{S$RSS1P!wf$SiS1Q!sc/7dblocksp,7i!s0%g00UAS1RQ11Q1NO2O5Q!sYCQ!sT$f5O2O5!{W'UcS1S!uj15Q1NO5!uf/W<S1Tg00XSS1U!sS0Q1NO4O1Q1TQ!s@2f5O4O1!uW,3Q!xh/Q!xc2!sn%!xd/Q!zG2!sH$!s;3f5O4S1V!z01pB1000!s+%f0!st'7!y54Q!~U&Q!~P35!}T$Q!~K3!s=';!s=9<!s=9!~<F5!yt&!~7/5!vX,?Q1@Q!~$3!v|$Q1BO3Q!}v'Q1V!v^0VQ!}S35!}S9!ux56!ux96!ux96!ux96!uxM6!ux66!uxB6!ux7D!sJ4S1W!v40W!v446!v45!zpFf7!zo4JQ13f7!#4P&Q1KQ10Q!#4F28!#4FQQ!#4A28f9O5S1X!#4A,!#3pAQ!sS%!#4<@9!#4</Q1PO1!#3WIQ1X!#4,N9!#4,'Q!#4$29Q1X!#4$,!#3\5Q1X!#3v:9!#3vPX!#3vCX!#3v59O4S1Y!#3v@9!x_4!|Z79!|Z99!|Z99!|ZM9!|Z69!|ZB9!|Z7Y!v<0Y!|F49!|F7!u_5:!u_9:!u_9:!u_M:!u_6:!u_B:!#3;E:O4S1Z!us0Z!us4:!us3!#39F;!#398;!#39A<!#39b<f=O5S1[!#39N[!#39D=!#39][!#39N=!#39<=Q1[!#39B[!#39:=!#39P[!#39C[!#395=O4S1\!#39@:!x_4!|A7=!|A9=!|AM=!|A6=!|AB=!|A7\!u}0\!|,4=!|,5!uF5>!uF9>!uFM>!uF6>!uFB>!~aF>O4S1]!uZ0]!uZ4>!uZ1!~_G?!~_9?!~_B@!~_c@fAO5S1^!~_O^!~_EA!~_^^!~_OA!~_=AQ1^!~_C^!~_;A!~_Q^!~_D^!~_6AO4S1_!~_A;!x_4!|$7A!|$MA!|$6A!|$BA!|$7_!uf0_!{l4A!{l3!u,5B!u,MB!u,6B!u,BB!~/FBO4S1`!uA0`!uA4B!uA/!~,GC!~,9C!~,BD!~,cDfEO5S1a!~,Oa!~,EE!~,^a!~,OE!~,=EQ1a!~,Ca!~,;E!~,Qa!~,Da!~,6EO4S1b!~,A<!x_4!{gKE!{g6E!{gBE!{g7b!uO0b!{S4E!{S1!tlIF!tl6F!tlBF!}UFFO4S1c!u$0c!u$4F!u$,!}SGG!}S9G!}SBH!}ScHfIO5S1d!}SOd!}SEI!}S^d!}SOI!}S=IQ1d!}SCd!}S;I!}SQd!}SDd!}S6IO4S1e!}SA!{NFH!{N6I!{NBI!{N7e!u80e!{:4I!{:/!t?2J!t?BJ!|gFJO4S1f!tS0f!tS4J!tS'!|eGK!|e9K!|eBL!|ecLfMO5S1g!|eOg!|eEM!|e^g!|eOM!|e=MQ1g!|eCg!|e;M!|eQg!|eDg!|e6MO4S1h!|eA!zy/L!zyBM!zy7h!te0h!ze4M!ze,!t%>N!{|FNO4S1i!t=0i!t=4N!t=%!{zGO!{z9O!{zBP!{zcPfQO5S1j!{zOj!{zEQ!{z^j!{zOQ!{z=QQ1j!{zCj!{z;Q!{zQj!{zDj!{z6QO4S1k!{zA!zc;P!zc7k!tQ0k!zO4Q!zOMR!zO9R!zOBS!zO'g00YhS1l!zTXSfTO5S1m!zTOm!zTETO6S1nO3S1o!zZZm!zZOT!zZ%S1p!z]7TQ1mO5S1q!z`Am!z`;TO4S1rO1S1sO3S1t!ziKmO4S1u!xJ&S1v!zo;!sN$w!zr4!tE$xO3S1yO2S1zO2S1{O2S1|O2S1}O2Q1l!sy'7!sy7~!#{{:!sF%20!sA$:!sA71!sA$;!sA7!#V46!sA&!t:%!#C9D!yY$S2!#M~$>!sm13S2!#3P'!}E7!t9&6!}I&S27!}L-w!|U0w!}L3!sb&8O3O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2fOQ1lQ20Q2?!t`$5g00ZCS2@Q1Fg00Z_S2AQ!y/$2BO2g00\7S2CQ2Bg00\SS2Dg00]0S2Eg00]NS2Fg00^3S2GO1O1S2HQ!s@$^XS2IQ!s%,!sD$O1S2JO1S2KO1S2LO2S2M!#<<'5Q!tQ'_=S2N!tQ&OO2Q2@Q2Og00`US2PQ2HQ1xO2S2Q!sa0g00a2S2Rg00aOS2SO1Q1s!sc%1sQ2S!t612RQ2MO1S2T!$&u3TO4S2UO2Q2CQ2UQ!tp32T!#6I3!sX$V!sX&V!sX41F!u#$Q2CQ1x!sv5EQ2F!s%'!vD+WO1S2X!#6~3!t8$Y!v1&Y!sb1!s%5IQ!w/%Z!s|%!s$1S2[!uO3g00bmS2\!tB6]!uT&]!v-6g00dGS2^!s]6_!s]&_Q!xW8e^S2`!s]6a!s]&aQ2DQ!yh$Q2ZO1S2bO2S2c!tO6g7S2d!sp6e!sp&e!u-9hNS2f!s]6g!s]&g!s]9ifS2h!s]6i!s]&i!s]9k?S2j!s]6k!s]&k!s]9l[S2l!s]6m!s]&m!v{9n4S2n!s]6o!s]&oQ!vh-6!$5|$oLS2p!sZ6qQ1?!sH$10dS2rQ2oQ1FO2Q1F!wb$GO1n010!s#$20000!#7F%!u:+11AS2s!t#6t!t[&t!|D8!#?F>!se$uO3S2v!sj&v!yD-!{g%W!{O%wO1S2xO2S2y!vF512XS2z!t7-!s{%{!|s&{Q!#3n/!s^-40S2|!s^4}!t[&}Q!t;%g015HS2~!#7d%2Ug015aS30O3O1!t0$|!u[>UO4O3Q!#5K%D!sB4S31O!#Cy'!tr%!t8+1xQ1FO3O1S32!#B`-!#BV9U!#BV$Q2P!xY%Q2r!#5p3UO4Q30O2S33!xe'Q2H!xh1Q!ta$3!ta%Q15g017:S34!x'4!tb5g018SS35!tgB33!xS'!z54!tK69jS3!t7%!zQ$2CQ1Ff0!wk$f0!#6?0w!#5s'2O2i201cpB0120S37g01:KS38!vX$2Q!$IF$1:hS39!zT53:O3S3;O!t?+!uY$3;O2Q2x!wl&!{}&<@S3<!sh6=!y\%3=!{}&!s$S!|U02A!#DD4!#GV1TfUO5S3>O4S3?O1S3@!tO&@!}N72NQ!sL%A!|3%3A!za9Q!sw%BO2S3C!sl12RQ!#=9$T!sq&D!sq&D!#=A4!#=93!s~&E!tr&E!#=:E!sY&F!sY&F!uM73B!sD&B!sw5!#<y3!sw&G!u,&GQ!#<=4Q!#<81!sY&H!t4&H!u,7!#<41!sY&I!sY&I!wT8`!sY7J!sY&JQ!#;v4Q!#;q1!sY&K!sY&K!tg8f!sY7L!sY&L!sY8h!sY7M!sY&M!sY8j!sY7N!sY&N!sY8l!sY7O!sY&O!vP8n!sY7P!sY&P!#;^2Q!#;Y1!sV$!#5|+3P!#;RNQ!#;M1!tK&Q!tK&Q!#;NR!sf&RO3S3S!sk&SQ!#;/4Q!#;&/!sV%T!z{&TQ!}U0!sY,|!sY4!#G>%3U!t1'!#9f'3EQ!#:sH!#4'3UfVO5S3V!#;2<Q3VO4S3WO!#;3:3B!#;3%!#;0D!sr$!u1%!#;1<!sK$!#;2%X!#;2=W!#9e/Q!#;,1!y?&!t`4!#;%1!t`63X!#;&=!tC3!ux%7Q!#:=/Q!#:81!tZ$O3S3Y!#:62YO!#:61Q!#:11!yy&Z!xi&Z!#:2YO2fK!yr-!#:33fVO4O1S3[!t6&[!#9q9!s]3WO4S3\O1S3]!{6&]!#Ah9!sP$^O2S3_!t#1!#:+-!sp$`!sp&`!#:+E!s}%!#Ky%3a!#:'E!sX%b!sX&b!#:&7^!sD&^!#:&E!sv%c!u&&c!#:%E!sX%d!t2&d!#:$E!sX%!#Me%3e!#:#E!sX%f!sX&f!#9~E!sX%!#N:%3g!#9}E!sX%h!sX&h!#9|E!sX%!#Ng%3i!#9{E!sX%j!sX&j!#9zE!sX%!#O<%3k!#9yE!sX%l!sX&l!#9xBfW!#9w/l!#9w^!tI%!#PZ%3m!#9vR!se%nO3S3!#Pg%3o!#9uD!sV$p!zo&pQ!}F0!sY,|!sY4q!t1&q!#9u4a!#9uIfXO4S3rO3S3s!#3-9!sH$tO2S3u!#9f:^!#9fKfX!#MpE!t@$v!#9g%w!#9g=t!#9g?!y-%!#9fB!t`53w!#9e=t!#9eVfW!#9d$x!#9d2xO!#9dA!yg%y!xW&y!#9cY!y_1!#9'4!w7$zO1S3!#U?%3{Q3u!s`1!#8d-!sQ$|!sQ&|!#8d63!#W,%3v!#8PF!tN$!#V&%3}!#8P7!#Xi%3t!#8PF!sv$~!tn&~!#8PFXO4S4!#Rg$Q40!#8PF!sX$1!sX&1!#8PF!sX$2!sX&2!#8PF!sX$3!sX&3!#8PF!sX$4!sX&4!#8PF!sX$5!sX&5!#8PF!sX$6!sX&6!#8PF!sX$7!sX&7!#8PF!sX$8!sX&8!#8PCX!#8P-48!#8P_!tI$9!tI&9!#8PC3rO3S4:!sV&:!#8<D!sV$;!z[%4;!|v1!{V,s!{V&s!#8&4v!#8&JY!#^n=YO4S4<O!#Ja;t!#7yLY!#7yEY!#J_&4=!#7v<!t^$!#7v=X!#7vG!t]44=!#7v<!tA4!#7vHXO4O3S4>!#7v14>O!#7vB!yt$?!yD&?!#7vW!yr1!#]eDXfYO5S4@O4S4AO1S4!#Zx%4B!}@8NQ!sL%C!za&C!#Q<9!sw%DO2S4E!sl1!#8y,!sq%F!sq&F!#]eF!s~%G!tr&G!#96E!sY&!#\9%4H!uM74D!sD&D!#97E!sw&I!u,&I!#]eF!sY%!#\W%4J!#99E!sY&!#\W%4K!#9:E!sY&!#\W%4L!#]eF!sY%!#\W%4M!#9<E!sY&!#\W%4N!#9=E!sY&!#\W%4O!#9>E!sY&!#\W%4P!#9?E!sY&!#[e%4Q!#9@E!sY&R!sY&R!#]eC4@!#9B/R!#]e_!tK%!#\x%4S!#9CC!#[c2!sf%TO3S4!#\Z%4U!#9XC!sV%V!z{&VQ!}U0!sY,|!sY4W!t1&W!#9j34G!#]eZYfZO5S4X!#]e=4XO4S4YO!#:&:4D!#]eL4!#J~E!sK$!#:+%Z!#:+=Y!#]e@!y?%!#:,B!t`64Z!#:-=Y!#]eW4@!#:/$[!#:/2[O!#]eB!yy%\!xi&\!#:0WO2O2f0!yr-!#K%4ZO4O1S4!#]'%4!#]':Z!$:O%!~e/!#9D+!s{3[!s{%^!s{&^!#]6F[O4S4!$&h%4_!#9TE!sX%`!sX&`!}z8D!sX6!#^B%4a!#9gE!sX%b!u>&b!#KxF!sX$c!t2&c!#9eE!sX%!#]|%4d!#9dE!sX%!#]|%4e!#KxF!sX$!#]|%4f!#9bE!sX%!#]|%4g!#9aE!sX%!#]|%4h!#9`E!sX%!#]|%4i!#9_E!sX%!#]|%4j!#9^E!sX%!#]|%4k!#KxC[!#9\/k!#Kx_!tI$!#^m%4l!#9[R!se%mO3S4n!sj&n!#9ZD!sV$o!zo&o!~+&4aO!}s/!sa,|!sa4p!t9&p!#9b4_!#LNJ\O4S4qO3S4r!#3U9!sH$sO2S4t!#9S:a!#LWL\!#LWE!t@$u!#9T%v!#9T=s!#LZ@[!#LZG!t`44v!#9R=s!#LZW[!#9Q$w!#9Q2wO!#LZB!yo$!$=B%4x!#9PW!{^-!#8U<\!#8U$y!zL&y!#8U64u!tV&u!#8AF!x4$z!sX&z!|`74!#TO%4s!#8,F!sv$!#_B%4{!#8,F!sX$|!t2&|!#8,F!sX$!#_'%4}!#8,F!sX$~!sX&~!#8,F\O4S5!#^e%50!#8,F!sX$!#^e%51!#8,F!sX$2!sX&2!#8,F!sX$!#^e%53!#8,F!sX$!#^e%54!#8,F!sX$!#^e%55!#8,C\!#8,-55!#8,_!tI$!#_V%56!#8,C4qO3S5!#_T%57!#7qD!sV$8!z[%58Q4t!sV-!{V,r!y>&r!#7W4u!#7WJ]!#]#=]O4S59O!#I{;s!#7NL]!#7NE]!#Iy&5:!#7K<!t^$!#7K=\!#7KG!t]45:!#7K<!tA4!#7KH\O4O3S5!$;m25!$;m3!#7K3!yt$<!yD&<!#7KU!yp1!#\}D\f]O5S5=O4S5>O1S5!#^L%5?!}>8NQ!sL%@!z_&@!#PT9!sw%AO2S5B!sl1!#90,!sq%!#]p%5C!#\}F!s~%!#\+%5D!#94E!sY&!$<?%5E!uM75A!sD&A!#95E!sw&!#_+%5F!#\}F!sY%!#_+%5G!#97E!sY&!#_+%5H!#98E!sY&!$<?%5I!#\}F!sY%!#^f%5J!#9:E!sY&!#^f%5K!#9;E!sY&!#^f%5L!#9<E!sY&!#^f%5M!#9=E!sY&!#^f%5N!#9>E!sY&!#^f%5O!#\}C5=!#9@/O!#\}_!tK%!#_X%5P!#9AC!#Z{2!sf%QO3S5!#_7%5R!#9VC!sV%S!z{&SQ!}U0!sY,|!sY4T!t1&T!#9h35D!#\}Z]f^O5S5!$Op=Q5UO4S5VO!#:$:5A!#\}L5!$OoE!sK$!#:&%W!#:&=V!#\}@!y?%!#:'B!t`65W!#:+=V!#\}W5=!#:,$X!#:,2XO!#\}B!yy%Y!xi&Y!#:-U!s$%!#\}'!#JV=^O4O1S5Z!zY&Z!#\,F_O4S5!$<C%5[!#8\E!sX%!#_F%5\!}&8D!sX6!$aZ%5]!#8oE!sX%!#^E%5^!#J~F!sX$!#^E%5_!#8mE!sX%!#^E%5`!#8lE!sX%!#^E%5a!#J~F!sX$!$=a%5b!#8jE!sX%!#^E%5c!#8iE!sX%!#^E%5d!#8hE!sX%!#^E%5e!#8gE!sX%!#^E%5f!#8fE!sX%!#^E%5g!#J~C_!#8d/g!#J~_!tI$!#_6%5h!#8cR!se%iO3S5!#^n%5j!#8bD!sV$k!zo&k!#70%5]O2!s^-!sa,|!sa4!#^+%5l!#8j4[!#KTJ`O4S5mO3S5n!#KZ9!sH$oO2S5p!#8[:]!#K]L`!#K]E!t@$q!#8\%r!#8\=o!#K`@_!#K`G!t`45r!#8Z=o!#K`W_!#8Y$s!#8Y2sO!#K`B!yo$!$7^%5t!#8XU!{\05!$@|%5q!#7[F!wN$!#[y%5u!{z75!$C#%5o!#7GF!sv$v!{V&v!#7GF!sX$w!t2&w!#7GF!sX$!#_U%5x!#7GF!sX$!$>[%5y!#7GF!sX$!#^W%5z!#7GF!sX${!sX&{!#7GF!sX$!#^9%5|!#7GF!sX$!#^9%5}!#7GF!sX$!#^9%5~!#7GF`O4S6!#^9%60!#7GC`!#7G-60!#7G_!tI$!#_&%61!#7GC5mO3S62!sV&2!#73D!sV$3!z[%63Q5p!sV-!{V,!#m3%5n!#6q4q!#6qJa!#[G=aO4S64O!#HE;o!#6hLa!#6hEa!#HC&65!#6e<!t^$!#6e=`!#6eG!t]465!#6e<!tA4!#6eH`O4O3S66!#6e166O!#6eB!yt$!#ae%67!#6eS!yn1!#[ED`faO5S68O4S69O1S6!$A1%6:!}<8NQ!sL%!$A#%6;!#Nt9!sw%<O2S6=!sl1!#Iw,!sq%>!sq&>!#[EF!s~%!#]9%6?!#92E!sY&!$rR%6!$rR76!#_W%6<!#93E!sw&!$r}%6A!#[EF!sY%!$=?%6B!#95E!sY&C!sY&C!#96E!sY&!#^Z%6D!#[EF!sY%!#^Z%6E!#98E!sY&!$ss%6F!#99E!sY&!#^<%6G!#9:E!sY&!#^<%6H!#9;E!sY&!#^<%6I!#9<E!sY&!#^<%6J!#[EC68!#9>/J!#[E_!tK%!#_-%6K!#9?C!#YC2!sf%LO3S6!#^e%6M!#9TC!sV%N!z{&NQ!}U0!sY,|!sY4!#^b%6O!#9f36?!#[EZafbO5S6P!#[E=6PO4S6QO!#9~:6<!#[EL6P!#[EE6P!#:$'R!#:$=Q!#[E@!y?%!#:%B!t`66R!#:&=Q!#[EW68!#:'$S!#:'2SO!#[EB!yy%!#a0%6T!#:+S!s$'!#[E+!#Za4bO4S6!$AE%6!%?9GcO4S6!%?9%6!%?98D!sX6!$AF%6W!#83E!sX%X!|5&X!#J@F!sX$!#^h%6Y!#81E!sX%!$t$%6Z!#80E!sX%!#^,%6[!#J@F!sX$!#^,%6\!#8-E!sX%!#^,%6]!#8,E!sX%!$r2%6^!#8+E!sX%!#^,%6_!#8'E!sX%!#^,%6`!#8&E!sX%!#^,%6a!#J@Cc!#8$/a!#J@_!tI$!#^v%6b!#8#R!se%cO3S6!#^V%6d!#7~D!sV$e!zo&e!#6L%6WO2!s^-!sa,|!sa4!#^]%6f!#8-3!}g3c!#5w$!#K#FdO4S6gO3S6h!#K,9!sH$iO2S6j!#80:W!#K0Ld!#K0E!t@$k!#81%l!#81=i!#K3@c!#K3G!t`46l!#8/=i!#K3Wc!#8-$m!#8-2mO!#K3B!z$$!#PX%6n!#8,S!{k0!#7L2!w-$!#Z4%6o!{k76!$CJ%6i!#78F!sv$!$vU%6p!#78F!sX$!#\V%6q!#78F!sX$!$0%%6r!#78F!sX$!$93%6s!#78F!sX$!#_-%6t!#78F!sX$!#^<%6u!#78F!sX$!$qj%6v!#78F!sX$!#]v%6w!#78F!sX$!#]v%6x!#78F!sX$!#]v%6y!#78Cd!#78/y!#78_!tI$!#^g%6z!#78C!#4b$!#^e%6{!#6|D!sV$!$vA%6|Q6j!sV-!{V,!#lD%6h!#Gj4k!#6QJe!#ZR=eO4S6}O!#GR;i!#6HLe!#6HEe!#GP'~!#6E=}!#6E@d!#6EG!t]46~!#6E=}!#6EWdO4O3S70!#6E170O!#6EBdO4S7!#aH%71!#6EQ!yl1!#ZPDdfeO5S72O4S73O1S7!$A/%7!$A/8NQ!sL%5!z[%75!#N#9!sw%6O2S77!sl1!#ZP,!sq%!$?C%78!#ZPF!s~%!$w#%79!#3`6!#ZP2!sY%!#\w%7!#\w77!$Aw%76!#91E!sw&!#]J%7;!#ZPF!sY%!#[^%7<!#93E!sY&!%QT%7=!#94E!sY&>!sY&>!#ZPF!sY%!#^@%7?!#96E!sY&!#^@%7@!#97E!sY&!$:t%7A!#98E!sY&!#]z%7B!#99E!sY&!#]z%7C!#9:E!sY&!#]z%7D!#ZPC72!#9<-7D!#ZP_!tK%!#^l%7E!#9=C!#XN2!sf%FO3S7!#^K%7G!#9RC!sV%H!z{&HQ!}U0!sY,|!sY4!#^H%7I!#9d379!#ZPZeffO5S7J!#ZP=7JO4S7KO!#9|:76!#ZPL!t7$!u1$!#ZP=7J!#9~&7L!#9~<!t`$!#ZP=!y?%!#:#B!t`67L!#:$<!tC4!#:$G!tZ$O3S7M!#:%2MO!#ZPB!yy%!$@R%7N!#:&Q!s$,!#ZP/!#IP1fO4S7!#aF%7!%VC7!#@#2gO4S7!$@7%7P!#7YE!sX%Q!{[&Q!#IdF!sX$!$@V%7R!#7WE!sX%!$wt%7S!#7VE!sX%!#^M%7T!#IdF!sX$!#]t%7U!#7TE!sX%!#]t%7V!#7SE!sX%!#]t%7W!#7RE!sX%X!sX&X!#7QE!sX%!#]t%7Y!#7PE!sX%!#]t%7Z!#IdCg!#7N/Z!#Id_!tI$!#^e%7[!#7MR!se%\O3S7!#^E%7]!#7LD!sV$!$=J%7^!#5r%7P!|\%!s^&!sa,|!sa4!#^L%7_!#YvCg!#YvLhO4S7`O3S7a!#JQ9!sH$bO2S7c!#7V:P!#JTLh!#JTE!t@$d!#7W%e!#7W=b!#JW@g!#JWG!t`47e!#7U=b!#JWWg!#7T$f!#7T2fO!#JWB!z$$!$>e%7g!#7SQ!yh07!#bM%7b!#6\F!wJ$h!zk&h!#6\F!sX$!#ZN%7i!#6\F!sX$!$?&%7j!#6\F!sX$!$vr%7k!#6\F!sX$!$>{%7l!#6\F!sX$!%U#%7m!#6\F!sX$!#^b%7n!#6\F!sX$!#^8%7o!#6\F!sX$!$vB%7p!#6\F!sX$!#]r%7q!#6\Ch!#6\/q!#6\_!tI$!#^c%7r!#6\C!#4-$!#^a%7s!#6HD!sV$t!z[&tQ7!xu/!{V,!#lH%7a!#F\4d!#5uJi!#YB=iO4S7uO!#FD;b!#5lLi!#5lEi!#FB'!$y\=!t^$!#5i=h!#5iG!t]47!$y\=!tA4!#5iHh!#5i$!$y\27!$y\D!yt$!#b5%7!$y\P!yj1!#Y@DhfiO5S7yO4S7zO1S7!#a#%7{!}88NQ!sL%!#`u%7|!#Lo:!sw$}O2S7~!sl1!#Y@-zO1S80!sq%80!#Y@GyO4S8!#\U%8!$v{7!#Y@3!sY$2!sY&2!uM77!$BG%7}!#9/E!sw&!$?C%83!#Y@G!sY$!#];%84!#91E!sY&!$wE%85!#92E!sY&!#[\%86!#Y@G!sY$!$;q%87!#94E!sY&!%W/%88!#95E!sY&!#^>%89!#96E!sY&!#^>%8:!#97E!sY&;!sY&;!#98E!sY&!#]x%8<!#Y@Dy!#9:-8<!#Y@`!tK$!#^j%8=!#9;C!#Y@3!sf$>O3S8!#^I%8?!#9PC!sV%!$t$%8@Q!}U0!sY,|!sY4!#^F%8A!#9b381!#Y@ZifjO5S8B!#Y@=8BO4S8CO!#9z;}!#Y@L!t7$!u1$!#Y@=8B!#9|&8D!#9|<!t`$!#Y@>y!#Y@G!t`58D!#9~<!tC4!#9~G!tZ$O3S8E!#:#18EO!#Y@C!yy$!$@6%8F!#:$O!s$/!%G0-!#?K2jO4S8!#aA%8G!#7#EfkO4S8!#aC%8H!#I0F!sX$!#aB%8I!#6}E!sX%!$@c%8J!#6|E!sX%!$?p%8K!#I0F!sX$!$ww%8L!#6zE!sX%!$@7%8M!#6yE!sX%!#^I%8N!#6xE!sX%!#]p%8O!#6wE!sX%!#]p%8P!#6vE!sX%!%WZ%8Q!#I0Ck!#6t/Q!#I0_!tI$!#^a%8R!#6sR!se%SO3S8!#^A%8T!#6rD!sV$U!zo&U!#H;9!t$$V!|>%Q!#76?!su$!#^&%8W!#XzCk!#XzLlO4S8XO3S8Y!tt:!sH$ZO2S8[!#7898V!#J4Ll!#J4E!t@$\!#79%]!#79=Z!#J7@k!#J7G!t`48]!#77=Z!#J7Wk!#76$^!#762^O!#J7B!y:$!#^d%8_!#75OQ!#6P>!w&$!&4B%8`!#6PF!sX$!#Q6%8a!#6PF!sX$!#Z@%8b!#6PF!sX$!$u_%8c!#6PF!sX$!$>/%8d!#6PF!sX$!$u_%8e!#6PF!sX$!$>$%8f!#6PF!sX$!#]x%8g!#6PF!sX$!$/P%8h!#6PF!sX$!#]2%8i!#6PCl!#6P/i!#6P_!tI$!#]{%8j!#6PC!#3f$!#]y%8k!#6<D!sV$l!z[&lQ8!z[/!sY+8!#k^%8Y!#Ev4\!#5UJm!#XZ=mO4S8mO!#E^:8Z!#5LLm!#5LEm!#E\'n!#5I=m!#5I@l!#5IG!t]48n!#5I=m!#5IWl!#5I$o!#5I2oO!#5IB!yt$!#aM%8p!#5IM!yh1!#XXDlfmO5S8qO4S8rO1S8!#`=%8s!}68NQ!sL%!#`3%8t!#L/:!sw$uO2S8v!sl1!#XX,!sq%w!sq&w!#XXF!s~%!#[k%8!&le5!#XX4!sY%!$>{%8y!uM78!$AY%8!$AY5!#XX4!sw%z!u,&z!#XXF!sY%!#\S%8{!#9/E!sY&!$v<%8|!#90E!sY&!#Zt%8}!#XXF!sY%!$v>%8~!#92E!sY%9!$v?%90!#93E!sY&!#]V%91!#94E!sY&2!sY&2!#95E!sY&!%UU%93!#96E!sY&!#]8%94!#XXC8q!#98-94!#XX_!tK%!#^&%95!#99C!#VV2!sf%6O3S9!#]a%9!%U;D!sV%!$<v%98Q!}U0!sY,|!sY4!#]^%99!#9`4x!#XXZmfnO5S9:!#XX=9:O4S9;O!#9x;u!#XXL!t7$!u1$!#XX=9:!#9z&9<!#9z<!t`$!#XX=!y?%!#9{B!t`69<!#9|<!tC4!#9|G!tZ$O3S9=!#9}19=O!#XXB!yy%!$?L%9>!#9~M!s$1!$2r+!#HT4nO4S9?!zO&?!#HTFoO4S9!$?{%9@!#6KE!sX%!#`Z%9A!#6JE!sX%!$?y%9B!#HTF!sX$!$?x%9C!#6HE!sX%!$?w%9D!#6GE!sX%!$?+%9E!#6FE!sX%!#]a%9F!#6EE!sX%!#]0%9G!#6DE!sX%!$vo%9H!#HTCo!#6B/H!#HT_!tI$!#]y%9I!#6AR!se%JO3S9!#]Y%9K!#6@D!sV$L!zo&L!#G_9!t$$!|<&Q!#6\?!su$!#]B%9N!#W~Co!#W~LpO4S9OO3S9P!tt:!sH$QO2S9R!#6^99M!#IXLp!#IXE!t@$S!#6_%T!#6_=!$u}@!y[%!#I[C!t`49T!#6]=!$u{Wfo!#6\$U!#6\2UO!#I[B!y:$!$=F%9V!#6[MQ!#5t>!w$$!#^f%9W!#5tF!sX$!$=j%9X!#5tF!sX$!#Q2%9Y!#5tF!sX$!$=j%9Z!#5tF!sX$!$<y%9[!#5tF!sX$!$t`%9\!#5tF!sX$!$=A%9]!#5tF!sX$!$t`%9^!#5tF!sX$!#]T%9_!#5tCp!#5t/_!#5t_!tI$!$uQ%9`!#5tC!#32$!#]u%9a!#5`D!sV$!&3s%9bQ9RO!#5D59!#jB%9P!#523!~g%!#4yFq!#WJ=qO4S9!vt$!#4p8Q!#4pLq!#4pEq!#DN'd!#4m=c!#4m@p!#4mG!t]49d!#4m=c!#4mWp!#4m$e!#4m2eO!#4mB!yt$!#aI%9f!#4mK!yf1!#WHDpfqO5S9gO4S9hO1S9!#`~%9i!}48NQ!sL%j!zU&j!#Jw:!sw$kO2S9l!sl1!#WH,!sq%m!sq&m!#WHF!s~%!$>4%9!$>47!#WH2!sY%!$>5%9!$uG79!#ap%9!'?s5!#WH4!sw%!$uH%9!$uHF!sY&!$>U%9!$uIF!sY&!$=e%9!$uJF!sY&!#\Q%9!$uKF!sY&!$uL%9!$uLF!sY&!#Zr%9!$uMF!sY&!$uN%9!$uNF!sY&!$uO%9!$uOF!sY&!#]T%9!$uPF!sY&!#]T%9!$uQC!sV$!#96,!$uR_!tK&!$uS%9!$uSD!#UF2!sf%{O3S9!#]_%9|!#9LD!sV$}!z{&}Q!}U0!sY,|!sY4!#]\%9~!#9^4n!#WHZqfrO5S:0!#WH=:0O4S:!'Cx<9k!#WHL!t7$!u1$!#WH=:0!#9x&:2!#9x<:1!#WH@9!$RdG!t`6:2!#9z<!tC4!#9zG!tZ$O3S:3!#9{1:3O!#WHB!yy$:!#`P%:4!#9|K!s$3!$c<-!#Gx2rO4S:!#`6%:5!#5qEfsO4S:!$?9%:6!#5pE!sX%!#`U%:7!#GxF!sX$!$?7%:8!#5nE!sX%!#`V%:9!#5mE!sX%!$?5%::!#5lE!sX%!$?4%:;!#5kE!sX%!$?3%:<!#5jE!sX%!$>@%:=!#GxCs!#5h-:=!#Gx_!tI$!#^N%:>!#5gR!se%?O3S:!#]U%:@!#5fC!sV%!%UK%:!'IJ9!t$%B!{2%Q!#6&>!su%!#]>%:C!#VnCs!#VnLtO4S:DO3S:E!tt:!sH$FO2S:G!#6+9:!'>qLft!#H|E!t@$H!#6,%I!#6,=F!#I#@s!#I#G!t`4:I!#6'=F!#I#Ws!#6&$J!#6&2JO!#I#B!y:$!#^#%:K!#6%KQ!#5@>!v~$!$<|%:L!#5@F!sX$!$<|%:M!#5@F!sX$!#^`%:N!#5@F!sX$!$<|%:O!#5@F!sX$!#Q`%:P!#5@F!sX$!$<|%:Q!#5@F!sX$!$<3%:R!#5@F!sX$!$sn%:S!#5@Ct!#5@/S!#5@_!tI$!$=D%:T!#5@C!~V%!$t]%:!&mrD!sV%!&mr%:VQ:GO!#4h5:!#ib%:E!#4V3!~3%!#4EFu!#V:=uO4S:!'L/<:F!#4<Lu!#4<Eu!#C@'!'L,=:!'L,@!xT%!#49C!t]4:!'L'=:!'L'Wft!#49$!'L&2:!'L&C!yt%!#aE%:!'L%J!yd1!#V8DtfuO5S:[O4S:\O1S:!#`x%:]!}28NQ!sL%!$w1%:^!#Ig:!sw$_O2S:`!sl1!#V8,!sq%a!sq&a!#V8F!s~%!$>&%:!&4c7!#V82!sY%!$>'%:c!uM7:!#bY%:!%X;5!#V84!sw%d!u,&d!#V8F!sY%!$>K%:!$>K8^!sY7!#\%%:f!#9+E!sY&!$>M%:g!#V8F!sY%!$>N%:h!#9-E!sY&!#\O%:i!#9/E!sY&!$=_%:j!#90E!sY&!#Zp%:k!#91E!sY&!$t^%:l!#92E!sY&!$t_%:m!#V8C:!&m`/:m!#V8_!tK%!#^D%:n!#95C!#T62!sf%oO3S:!$:d%:p!#9JD!sV$q!z{&qQ!}U0!sY,|!sY4!#]Z%:!&]%4:b!#V8ZufvO5S:s!#V8>sO4S:tO!#9t;_!#V8Ms!#V8Fs!#9v'u!#9v=!'L<@!y?&!#9wB!t`6:u!#9x=!'L>W!tZ$O3S:v!#9y2vO!#V8B!yy%!#`N%:w!#9zI!s$5!#V8/!#GD1vO4S:!#`~%:!&6HGwO4S:!#`}%:!&6HG!sX$!#`2%:!&6HG!sX$!$?3%:!&6HG!sX$!#`Q%:!&6HG!sX$!$?1%:!&6HG!sX$!#`R%:!&6HGwO4S;!$?/%;!&6HDw!#56-;!&6H`!tI$!$?w%;1!#55R!se%2O3S;!$?U%;3!#54C!sV%4O2Q2@Q;4!#FO9!t$$5!zX%Q!#5P>!su%!#]:%;6!#U^Cw!#U^LxO4S;7O3S;8!tt:!sH$9O2S;:!#5R9;5!#HHLx!#HHE!t@$;!#5S$;!$=/=;!&kpAw!#HKG!t`4;!$=,=;!&kpXwO4O3S;!$=+2;!$=+C!y:%!#][%;!$='JQ!#4d>!v|$!$vM%;?!#4dF!sX$!#^C%;@!#4dF!sX$!$<r%;A!#4dF!sX$!$<r%;B!#4dF!sX$!#^Z%;C!#4dF!sX$!$<r%;D!#4dF!sX$!#R6%;E!#4dCx!#4d/E!#4d_!tI$!$=c%;F!#4dC!}z%!$=a%;!%V-D!sV%!$si%;HQ;:O!#445;!#i&%;8!#3z3!}W%!#3iFy!#U&=yO4S;IO!#B4:;9!#3`Ly!#3`Ey!#B2&;J!#3]=I!#3]@x!#3]G!t]4;J!#3]=I!#3]Wx!#3]$K!#3]2K!#3]C!yt$!#aA%;L!#3]G!yb1!#U$DxfyO5S;MO4S;NO1S;!#`r%;!+,#8NQ!sL%P!zQ&!$@U9Q!sw%QO2S;R!sl1!#U$,!sq%!&n=%;S!#U$F!s~%!#_'%;T!#3V6!#U$2!sY%!#_-%;U!uM7;!#bS%;!#bS5!#U$4!sw%!#_O%;V!#U$F!sY%!$>A%;!$>AF!sY&!$>B%;!$>BF!sY&!$>C%;!$>CF!sY&!#[}%;!$>DF!sY&!$>E%;!$>EF!sY&!$>F%;!$>FF!sY&!#\M%;!$>GF!sY&!$>H%;!$>HF!sY&!#Zn%;!$>IC!sV$!#92,!$>J_!tK&!$>K%;!$>KD!#R~2!sf%aO3S;!#]y%;b!#9HD!sV$!+%y%;cQ;!$>`7!#FV0!sY$!$t|%;d!#9Z4T!#U$ZyfzO5S;!%{M=Q;eO4S;fO!#9r;!$?2L!sr$!u1%!#U$=;!%{P';g!#9t=f!#U$@!y?%!#9uB!t`6;g!#9v=f!#U$W;M!#9w$h!#9w2hO!#U$B!yy%!#`L%;i!#9xG!s$7!'V@/!#Fh1zO4S;!#`|%;j!#FhF{O4S;!#`{%;k!#4bE!sX%!#`z%;l!#4aE!sX%!#`y%;m!#4`E!sX%!#`-%;n!#4_E!sX%!$?K%;o!#4^E!sX%!#`M%;p!#FhC{!#4\/p!#Fh_!tI$!$?t%;q!#4[R!se%rO3S;!$?R%;!%V<D!sV%!$u/%;!$u/9!t$%u!y~%Q!#4v?!su$!$?8%;v!#TNC{!#TNL|O4S;wO3S;x!tt:!sH$yO2S;z!#4x:!$jVLf|!#GlE!t@${!#4y%|!#4y=y!#Go@{!#GoG!t`4;|!#4w=y!#GoW{!#4v$}!#4v2}!#4vB!y:%!#^H%;~!#4uGQ!#40>|O4S<!#^f%<!'MCG!sX$!#]u%<!'MCG!sX$2!sX&!'MCG!sX$!#^=%<!'MCG!sX$!$=A%<!'MCG!sX$!$<h%<!'MCD|!#40-<!'MC`!tI$!#_E%<!'MCD!}F$<!$=W%<!$w-D!sV%!$w-%<8Q;zO!#3X5;!#hJ%;x!#A>4{!#35J}!#Sr=}O4S<!'MC<;y!#3+L}!#3+E}!#@|&<!'MC=<!#`QA|!#3%G!t]4<!'MC=<!#`QX|O4O3S<!'MC2<!'MCD!yt$!$A'%<!'MCF!y`1!#SpD|f}O5S<=O4S<>O1S<!#`l%<!'M3:!sL%!%X1%<!'M3:!sw%AO2S<!'M3<!sq%!'M3%<!'M3G!s~%!#_n%<!'M3G!sY%!#_o%<!&5i7<!#bM%<!'M3G!sw%F!u,&!'M3G!sY%!#_H%<!'M3G!sY%!$v+%<!'M3G!sY%!$u<%<!'M3G!sY%!%T8%<!'M3G!sY%!$>]%<!'M3G!sY%!#[y%<!'M3G!sY%!$>=%<!'M3G!sY%!$>>%<!'M3G!sY%!#\K%<!'M3D<!'M3/<!'M3`!tK%!$?2%<!'M3T!sf%QO3S<!$>k%<!'M3D!sV%!#]t%<SQ<!'M3D!sY%!#]t%<!'M34<!'M3[}f~O5S<!'M3><UO4S<!'M3<<!'M3M<!'M3F<!'M3'<!'M3=<!'M3A<!'M3H!t`5<!'M3=<!'M3X<!'M3$<!'M32<!'M3D!yy%!#`J%<!'M3f!#F44~O4S<!#`z%<!#`zFp+01@O4S<!#`|%<!#`|F!s[+!#`~%<!#`~F!s[+!#a$%<!#a$F!s[+!#a&%<!#a&F!s[+!#a+%<!#a+C!sX&!#4<,!#a-_!tO+!#a0%<!#a0S!sh+aO3S<!#a2%<!#a2D!sV%!#a2%<c!~f9!t'+d!yg%Q!#4_?!sx$!$?P%<e!#SYB!vh'!#4sHp+01AO4S<fO3S<g!t}=!sK$hO2S<i!#4j:d!#4jK!sw&O!#4lA!tF+j!#4q%k!#4q=h!#4q?!yv+!#4sB!ti8<k!#4u=h!#4uV!t^&O3S<l!#4w2l!#4wB!yU+!#^z%<m!#4yEQ!#42A!w/$!#_A%<n!#42I!s[$!#_D%<o!#42I!s[$!#_G%<p!#42I!s[$!#^Y%<q!#42I!s[$!$@u%<r!#42FA!#42/r!#42b!tO$!#_s%<s!#42C!}<%!$xD%<t!#3sD!sV$u!#3s%uQ<iO!#3T5<!$J^%<g!#@{4j!#3-M!%|i=!sE&S<vO!#@i;h!~}PB!~}I!%|o'<!+hw=!td$!~zAA!~zK!tf4<!+h}=!tG4!~zLA!~z%!+i$2<x!~zG!z4$!$B+%<!+i'D!yv1!#SkC!t0$!v%%5S<zO4S<{O1S<!$A_%<!%Yk8NQ!sL%!${$%<}!#GH:!sw$~O2S=0!sl1!#Sq-{O1S=1!sq%=1!#SqGzO4S=!x$$CQ=!#`y7!#Sq3!sY$!#`z%=!%Xh7<!#cv%<!%[J5!#Sq5!sw$!$@Z%=4!#SqG!sY$!#aB%=!$w+F!sY&!#`R%=!$w,F!sY&!#`U%=!$w-F!sY&!$5'%=!$w/F!sY&!$w0%=!$w0F!sY&!$w1%=!$w1F!sY&!$w2%=!$w2F!sY&!#]-%=!$w3F!sY&!$w4%=!$w4C!sV$!#4w+=!$w5_!tK&!$@Y%=!$w6S!sf&?O3S=!$?r%=!$w7D!sV%!$w7%=AQ!}U0!sY,|!sY4!$?q%=B!#9t3=2!#SqYp+01Bp+01CO5S=C!#Sw==CO4S=DO!#:4;~!#SwL!t7$!u7$!#Sw==C!#:0&=E!#:0<!t`$!#Sw>z!#SwG!t`5=E!#:+<!tC4!#:+G!tZ$O3S=F!#:&1=FO!#SwC!z#$!#a_%=G!#:$C!s$;!#Sw/!#F94!xR$!#b:%=H!#3^Ep+01DO4S=!#b<%=I!#3`E!s[+!#b>%=J!#3bE!s[+!#b@%=K!#3dE!s[+!#bB%=L!#F9FD!#3h/L!#F9b!tO$!#c8%=M!#3jR!sh+NO3S=!#bq%=O!#3lD!sV$!$@H%=P!#ED<!t'$Q!y5%Q!#43?!sx$!#b1%=R!#SEFD!#SEOEO4S=SO3S=T!t}=!sK$UO2S=V!#489=Q!#GFOE!#GFH!tF$W!#4?%!$v|==U!#GICD!#GIJ!ti4=!$w&=!tG4!#GIKD!#4E$!$w,2=!$w,C!yU+!#`5%=!$w0DQ!#3SA!w,$!#`O%=[!#3SI!s[$!#`O%=\!#3SI!s[$!#`O%=]!#3SI!s[$!#`O%=^!#3SFE!#3S/^!#3Sb!tO$!#aC%=_!#3SC!|]%!#`J%=`!#3<D!sV$!$ym%=aQ=VO!~u6=!#lc%=!#lc4!|1%!~OJF!#Rf@FO4S=bO!#?X:=U!~FPF!~FIF!#?\'c!~C>b!~CDE!~CK!tf4=c!~C>b!~C[E!~C%d!~C3d!~CG!z4$!#dg%=e!~CB!yt1!#RdGE!v#%5S=fO4S=gO1S=!$|g%=!&<78NQ!sL%i!zi&i!#F5:!sw$jO2S=k!sl1!#Rd,!sq%!&:K%=l!#RdF!s~%!#am%=!$Ai7!#Rd2!sY%!#aO%=!$zr7=!$DH%=!$~F5!#Rd4!sw%!+i2%=o!#RdF!sY%!#ai%=!#ai8^!sY7!#ag%=!#ag8`!sY7!#ae%=r!#RdF!sY%!#`o%=s!tg8f!sY7!#`r%=!%Z88h!sY7!%Z8%=u!#9UE!sY&!$A~%=v!#9SE!sY&!$xh%=w!#9QE!sY&!$6l%=x!#RdC=f!#9M/x!#Rd_!tK%!#]}%=y!#9KC!#Pb2!sf%zO3S=!$xd%=!'PGD!sV%!&nP%=|Q!}U0!sY,|!sY4!$xc%=}!#9r4m!#Rd]Fp+01GO5S=~!#Rd>~O4S>0O!#:2;j!#RdM~!#RdF~!#:-&>1!#:-<!t`$!#Rd=!yE%!#:+B!t`6>1!#:&<!tC4!#:&G!tZ$O3S>2!#:$1>!tG$!#Rd?!z#$>!#a~%>3!#9~A!s$=!#Rd/!#EZ4GO4S>!$DV%>4!#3'Ep+01HO4S>!#b=%>5!#3,E!s[+!#b?%>6!#3/E!s[+!#bA%>7!#EZFH!#33->7!#EZb!tO$!#c7%>8!#35R!sh+9O3S>!#bp%>!,JND!sV%!'R%%>;!#De<!t'$<!xX%Q!#3V>!sx%!#bY%>=!#R/FH!#R/OIO4S>>O3S>?!t}=!sK$@O2S>A!#3[9><!#FgOI!#FgH!tF$B!#3b%C!#3b=@!#FjCH!#FjJ!ti4>C!#3f=@!#FjZH!#3h$D!#3h2DO!#FjE!yU$!$C]%>E!#3jAQ!~tB!w'$!${x%>F!~tJ!s[$!#`z%>G!~tJ!s[$!#`I%>H!~tGI!~t0H!~tc!tO$!#a=%>!&:iD!{~%!#a8%>J!~]E!sV$K!~]&KQ>AO!~>6>!$K,%>?!~+4!{R%!}pJJ!#QP@JO4S>LO!#>D:>@!}gPJ!}gI!'UC'>M!}d>L!}dDI!}dK!tf4>M!}d>L!}d[I!}d%N!}d3N!}dG!z4$!#dD%>O!}d@!yr1!#QNGI!u}%5S>PO4S>QO1S>!#d/%>!%_#8NQ!sL%!$G0%>S!#Dw9!sw%TO2S>U!sl1!#QN,!sq%!$|j%>V!#QNF!s~%!$|j%>!$|j7!#QN2!sY%!$|j%>!$|j7>!#[7%>!%#j5!#QN4!sw%!-Jn%>Y!#QNF!sY%!#a}%>!$C48^!sY7!#aa%>!,~U8`!sY7!#a_%>\!#QNF!sY%!#a]%>!$C-8f!sY7!#a[%>!+248h!sY7!#`e%>!+258j!sY7!#`h%>`!#9QE!sY&!&;f%>a!#9OE!sY&!$BS%>b!#QNC>P!#9K/b!#QN_!tK%!%\L%>c!#9IC!#OL2!sf%dO3S>!#]R%>e!#9^D!sV$f!z{&fQ!}U0!sY,|!sY4!$8&%>!$8&4>W!#QN]Jp+01KO5S>h!#QN=>hO4S>iO!#:0;T!#QNL>!'WrE!sK$!#:+%j!#:+=!+2h@!yE&!#:&B!t`6>j!#:$=!+2jW!tZ$O3S>k!#9~2kO!#QNB!z#%!$|`%>l!#9|?!s$?!#QN/!#D{4KO4S>!#bQ%>m!~PFp+01LO4S>!#bS%>n!~RF!s[+!$D|%>o!#D{FL!~V0o!#D{b!tO$!#c,%>p!~XS!sh+qO3S>!#bf%>r!~ZE!sV$!-`m%>s!#D-<!t'$t!w{%Q!~y@!sx$!#bO%>u!#PqFL!#PqOMO4S>vO3S>w!t}=!sK$xO2S>y!~~;t!#F0OM!#F0H!tF$z!#3,%{!#3,=x!#F3CL!#F3J!ti4>{!#31=x!#F3ZL!#33$|!#332|O!#F3E!yU$!#cN%>}!#35?Q!~=B!w%$!$A2%>~!~=JMO4S?!$}g%?0!~=G!%=`/?0!~=c!tO$!$~^%?!%]UD!{G$?2!sV&!+lwD!sV%!'TZ%?3Q>!sV/!sY+>!#kh%>w!#=H4z!}9NN!#P:@NO4S?!zR$!}09x!}0PN!}0IN!#=4&?!+m'=!td$!},AM!},K!tf4?!+m1=!tG4!},L!%=3$?!+m42?6!},G!z4$!#dg%?!+m7>!yp1!#P8GM!u{%5S?8O4S?9O1S?!#cb%?!+m#:!sL%!#cX%?!+m#:!sw%<O2S?!+m#<!sq%!+m#%?!+m#G!s~%!#X~%?!+m#G!sY%!$F$%?!+m#7?!$I3%?!+m#G!sw%!$FI%?!+m#G!sY%!$FI%?!+m#G!sY%!%_=%?!+m#G!sY%!$~N%?!+m#G!sY%!#ao%?!+m#G!sY%!#aU%?!+m#G!sY%!#aS%?!+m#G!sY%!#aQ%?!+m#G!sY%!#`[%?!+m#G!sY%!#`^%?!+m#D?!+m#/?!+m#`!tK%!$C`%?!+m#T!sf%LO3S?!$BG%?!+m#D!sV%!+m#%?NQ?!+m#D!sY%!#]E%?!+m#4??!#P8]Np+01OO5S?!+m,>?PO4S?!+m,<?!+m,M?!+m,F?!+m,'?!+m,=?!+m,A?!+m,H!t`5?!+m,=?!+m,X?!+m,$?!+m,2?!+m,D!z#%!#_4%?!+m,h!#DD5OO4S?!%`S%?U!#DDI!y/$!&wu%?V!#DDF!#[3/?V!#DDb!tO$!#cA%?W!}{S!sh+XO3S?!%#B%?Y!}}E!sV$!,Lj%?Z!#CO<!t'$[!wF%Q!~D@!sx$!#bE%?\!#O[FP!#O[OQO4S?]O3S?^!t}=!sK$_O2S?`!~I;[!#EQOQ!#EQH!tF$a!~P&b!~P>_!#ETCP!#ETJ!ti4?b!~T>_!#ETZ!#[h$?c!~V3cO!#ETE!yU$!%aN%?d!#ETKn!w#9!#cW%?e!}^GQ!}^0e!}^c!tO$!&A4%?f!}^D!zh%!#dM%?g!}GE!sV$!+6b%?hQ?!&;M7?!#k#%?^!#<44a!|ZNR!#N|@RO4S?!#e-<?_!|QPR!|QIR!#;x'!#e2=?i!|NDQ!|NK!tf4?!#e6=?i!|N[Q!|N%!#e82?k!|NG!z4$!#e:%?!#e:<!yn1!#NzGQ!uy%5S?mO4S?nO1S?!#d'%?!%bG8NQ!sL%!&zA%?p!#BK:!sw$qO2S?r!sl1!#Nz-!sq$!#bT%?s!#NzG!s~$!$F9%?!$F97!#Nz3!sY$!#bh%?!,O07?!$Hs%?!&|,5!#Nz5!sw$!,O1%?!,O1F!sY&!#Ym%?!,O2F!sY&!$FW%?!&?iF!sY&!$Ee%?!&?jF!sY&!&?k%?!&?kF!sY&!$F-%?!&?lF!sY&!$}4%?!&?mF!sY&!#aa%?!&?nF!sY&!#aI%?!#aIF!sY%@!#aG%@!#aGC!sV$!#4o+@!#aE_!tK&!#aC%@!&?rS!sf&2O3S@!$C`%@!&?sD!sV%!$~?%@4Q!}U0!sY,|!sY4!$C$%@5!#9l4t!#Nz]Rp+01SO5S@6!#Nz=@6O4S@7O!#:+;q!#NzL!t7$!u7$!#Nz=@6!#:$&@8!#:$<!t`$!#Nz>m!#NzG!t`5@8!#9|<!tC4!#9|G!tZ$O3S@9!#9z1@9O!#NzC!z#$!#`c%@:!#CH=!s$A!%x,/!#Ce4SO4S@!%%l%@;!#CeFT!}D/!sx6!sF$!#Cy`TO4S@!#`i%@<!}ZS!sh+=O3S@!%%e%@>!}\E!sV$!'Xj%@!$G&=!t'$@!v}%!}{A!sx$!%_=%@A!#NYFT!#NYOUO4S@BO3S@C!t}=!sK$DO2S@E!~$:@@!#E-OU!#E-H!tF$F!~/&G!~/>D!#E1CT!#E1J!ti4@G!~3>D!#E1ZT!~5%H!~53HO!#E1E!yU$!#ct%@I!#E1@!};;U!};BU!};e!x,$!#e8%@J!};D!zE%!#dC%@!'ZwD!sV%!'Zw%@LQ@!-cu7@!#jf%@!'&Y4!yq%!|7JV!#N6@VO4S@!uW$!|-9D!|-PV!|-I!/B<'@N!|'>M!|'DU!|'K!tf4@N!|'>M!|'[U!|'%O!|'3O!|'G!z4$!%g4%@P!|':!yl1!#N4GU!uw%5S@QO4S@RO1S@!&~i%@!+sY8NQ!sL%!/J?%@!%'l9Q!sw%UO2S@V!sl1!#N4,!sq%W!sq&W!#N4F!s~%!$Fg%@!+r[7!#N42!sY%!#bk%@!+r\7@!#e~%@!+u:5!#N44!sw%!#c4%@Z!#N4F!sY%!$Fg%@!%%J8^!sY7!#cH%@!-0z7!#N42!sY%!$Fg%@]!#N4F!sY%!#Zf%@!$Fg8f!sY7!$Fg%@!$Fg8h!sY7!$Fg%@!$Fg8j!sY7!$Fg%@!+:F8l!sY7!$Fg%@!+:G8n!sY7!$Eu%@c!#N4C@!#`U/@c!#N4_!tK%!#bm%@d!#CXR!sf&eO3S@!#a@%@f!#9XD!sV$g!z{&gQ@!%+L7!#C70!sY$!$}b%@!,CE4@X!#N4]Vp+01WO5S@!+iF=Q@iO4S@jO!#:&;!%+vL!sr$!u7%!#N4>!+iI'@!%dV=!t`$!#N4=@!#a4G!t`6@!%dR=!tC4!#9zG!tZ$O3S@!%dP2@!%dPC!z#&!$F4%@!%dNF!s$9!03;%!#CB7W!#CBAW!#CBdXO4S@!$Gm%@!'#6S!sh+oO3S@!$FV%@!'#8D!sV%!'#8%@q!#BM<!t'$r!vH%!}FA!sx$!%&F%@s!#MWFX!#MWOYO4S@tO3S@u!t}=!sK$vO2S@w!}K;r!#DOOY!#DOH!tF$x!}R&y!}R>!%c-DX!#DRJ!ti4@y!}V>!%c-[!/<8$@z!}X3zO!#DRE!yU$!#d:%@{!#DRC!|19!v{$!#dL%@|!|1D!y;%!#dI%@}!{rE!sV$!/KS%@~Q@w!{S7@!#j@%@!$N&4@x!{,NZ!#LM@ZO4SA!%+5<@v!z|PZ!z|IZ!#9M&A!%+9=A0!zyDY!zyK!tf4A!%+==A0!zy[Y!zy$A!%+?2A2!zyGYO4SA!#g_%A!%+A8!yj1!#LKGY!uu%5SA4O4SA5O1SA!%'-%A!%'-8NQ!sL%7!z_%A7!#?t9!sw%8O2SA9!sl1!#LK,!sq%:!sq&:!#LKF!s~%!#bV%A!%eD7!#LK2!sY%!#aL%A!#aL7A!%'m%A!%g~5!#LK4!sw%=!u,&=!#LKF!sY%!#b1%A>!#Hy7^!sY7!$F7%A!&D>8`!sY7!$F7%A@!#LKF!sY%!#bH%A!&~-8f!sY7!$Eq%A!$Eq8h!sY7!#Z1%A!&~08j!sY7!$Eq%A!+;}8l!sY7!$Eq%A!&EA7!#LK2!sY%!$Eq%AF!#LKCA4!#Bb-AF!#LK_!tK%!$Fc%AG!#BLR!sf&HO3SA!#aL%AI!#9VC!sV%J!z{&JQ!}U0!sY,|!sY4!#`0%AK!#9h3A;!#LK]Zp+01[O5SAL!#LK=ALO4SA!v>$!#:$7A8!#LKLAL!#LKEAL!#9|'!#_K=!t`$!#LK=!yE%!#9zB!t`6A!#_G=!tC4!#9xG!tZ$O3SA!#_E2A!#_EC!z#&!#_C%A!#_C:!s$E!$CU/!#B84[O4SA!&|d%A!0'RSp+01\O4SARO3SA!#`1%A!0'TD!sV%!#`;%A!%e%=!t'$U!u@%!|>A!sx$!$E9%AV!#KCF\!#KCO]O4SAWO3SAX!t}=!sK$YO2SAZ!|C;!%[`P]!#CEH!tF$[!|J&\!|J>Y!#CHC\!#CHJ!ti4A\!|N>Y!#CHZ!/&T$A]!|P3]O!#CHE!yU$!#a|%A^!#CHD!{R0!x\%!#b/%A_!{;E!sV$!+uK%A`QAZ!zt7A!#gK%AX!#7z4[!zNN^!#Jd@^O4SAaO!#7b;Y!zEP^!zEI^!#7f'!$Hk=!td$!zBA]!zBK!tf4A!$Hk=!tG4!zBL]!zB%!$Hk2A!$HkG!}R$!#d|%A!$Hk6!yh1!#JbG]!us%5SAeO4SAfO1SA!$G+%Ag!#Jb:!sL$!$Fz%A!-7a9Q!sw%iO2SAj!sl1!#Jb-!sq$!-mq%Ak!#JbG!s~$!$BB%Al!#JbG!sY$!#`m%A!0'n7A!'%H%A!-3sF!sw&n!u,&n!#JbG!sY$!$C8%Ao!#JbG!sY$!#_o%Ap!#JbG!sY$!$AY%Aq!#JbG!sY$!%#f%Ar!#JbG!sY$!#`-%As!#JbG!sY$!$D;%At!#JbG!sY$!#Xy%Au!#JbG!sY$!%cN%Av!#JbG!sY$!$Cu%Aw!#JbDe!#Jb/w!#Jb`!tK$!$Dg%Ax!#JbT!sf$yO3SA!$DF%Az!#9TD!sV$!/Kf%A{QA!-4<7!#AJ0!sY$!#^u%A|!#9f4l!#Jb]^p+01_O5SA!&vC=QA}O4SA~O!#9~;!-4lL!sr$!u7%!#Jb>!&vF'B0!#9z=~!#JbAe!#JbH!t`4B0!#9v=~!#JbXeO4O3SB1!#9t1B1O!#JbCeO4SB!to$CQB2!#Jbd!#J,E!-z&$B!#^u%B!$GVD!sj6`O4SB!sm$!-57%B5!#@x<!sS$6!tw%!{u@!sx%!$};%B7!#JAF`!#JAOaO4SB8O3SB9!t}=!sK$:O2SB;!{z:B6!#BzOa!#BzH!tF$<!|%&!0'g=B:!#B}C`!#B}J!ti4B!0'm=!tG4!#B}K!-qN$B!0'p2B!0'pC!yU+!#a$%B?!#B}C!zx/!xZ%!&~V%B@QB;!zB7B!&L;%B!+}u4!wV%!ytJb!#Ig@bO4SBAO!#6g:B:!ykPb!ykIb!#6k'B!yh>A!yhDa!yhK!tf4BB!yh>A!yh[a!yh%C!yh3C!yhG!|x$!#ds%BD!yh4!yf1!#IeGa!uq%5SBEO4SBFO1SB!#cI%B!%e[8NQ!sL%!'bP%BH!#=69!sw%IO2SBJ!sl1!#Ie,!sq%!%cf%BK!#IeF!s~%!&Eq%BL!#IeF!sY%!%%Z%B!&D{7B!#eI%BI!#IeF!sw%!%%{%BN!#IeF!sY%!%%{%BO!#IeF!sY%!#`6%BP!#IeF!sY%!#_[%BQ!#IeF!sY%!%`n%BR!#IeF!sY%!#_z%BS!#IeF!sY%!%#%%BT!#IeF!sY%!$?N%BU!#IeF!sY%!#`9%BV!#IeF!sY%!$}V%BW!#IeCB!&@%/BW!#Ie_!tK%!#ZU%BX!#IeS!sf%YO3SB!%a|%BZ!#ALC!sV%[!z{&[Q!}U0!sY,|!sY4!$B8%B!$~Z4BL!#Ie]bp+01cO5SB!/gG=QB]O4SB^O!#9|;I!#IeLB!#d&E!sK$!#9x%_!#9x=^!#Ie@B!&@`G!t`6B_!#9t=^!#IeWB!&@\$B`!#9r2`O!#IeB!z#%!$E2%Ba!#Ieg!#HyB!-hu$B!+zH%Bb!#@/<c!v[%!{'B!t16!-Za$B!$FL%Bc!#I/Fd!#I/O!#Mx%d!u3=eO4SBeO!{>;!sX6d!$=o$!#BPKe!#BPH!tW$f!{Y&!'c^=!t{$!#BS@d!#BSJ!ti4B!'cb=!tG4!#BSK!xV&!'cd2B!'cdC!sc&SB!#aD%Bi!#BS:!z2+B!#eg%B!'i|4!v|%!yPJf!#Hc@fO4SB!$IU<Be!y9Pf!y9If!#5i'!$IY=Bj!y6De!y6K!tf4B!$I]=Bj!y6[!}\&!$I_2B!'/1G!|F$!#gr%B!$Ia2!#4=0!#HaGe!uo%5SBnO4SBoO1SB!#fr%Bp!#Ha:!sL$!$GY%B!$GY9Q!sw%rO2SBs!sl1!#Ha-!sq$!'e$%Bt!#HaG!s~$!#eo%B!001F!sY&!#eo%B!#eo7B!#hQ%Br!#HaG!sw$!,\E%Bw!#HaG!sY$!#eC%Bx!#HaG!sY$!%'+%By!#HaG!sY$!#ed%Bz!#HaG!sY$!$Ep%B{!#HaG!sY$!#eg%B|!#HaG!sY$!$Ea%B}!#HaG!sY$!%'+%B~!#HaGnO4SC!%'+%C0!#HaG!sY$!%&:%C1!#HaDn!#Ha-C1!#Ha`!tK$2!tK&2!#HaT!sf$3O3SC!&G3%C4!#HaC!sV%!#bp%C5Q!}U0!sY,|!sY4!$B|%C!+D84Bu!#Ha]fp+01gO5SC7!#Ha=C7O4SC8O!#9z;!$R+L!sr$!u7%!#Ha=C7!#9v&C9!#9v<!t`$!#Ha>n!#HaG!t`5C9!#9r<!tC4!#HaInO4O3SC:!#9p1C:O!#HaC!z#$!$Fy%C;!#Haa!y{9!#?}5!,'{$C!$Gf%C<!#GYFg!#GYOh!#A/@hO4SC=O!z3;C=!#A/Oi!#A/H!$cb'C>!z7=!t{6iO4SC?!#AFCh!#AFJ!t}4C>!zR>?!#AFZ!-NM$C@!zT3@O!#AFE!wg$!$Ja%CA!#AF5!wr,?!wrPj!wrIj!wr+B!wrPjO4SCC!wrDi!wrK!t}4C!#gw=CC!wr[i!wr%!&Nu2C!&NuG!z^$!$M9%C!&Nu0!~t1!#F8Gi!um%5SCFO4SCGO1SC!%kH%C!'jR8NQ!sL%!0p:%CI!#9a:!sw$JO2SCK!sl1!#F8,!sq%!%+9%CL!#F8F!s~%!#g@%CM!#F8F!sY%!'iO%C!'iO7C!%-m%CJ!#F8F!sw%!1jz%CO!#F8F!sY%!#g@%CP!#F8F!sY%!#g@%CQ!#F8F!sY%!#g@%CR!#F8F!sY%!#g@%CS!#F8F!sY%!#g@%CT!#F8F!sY%!#g@%CU!#F8F!sY%!#g@%CV!#F8F!sY%!#g@%CW!#F8F!sY%!#fN%CX!#F8CCF!#F8/X!#F8_!tK%!%'<%CY!#F8S!sf%ZO3SC!%&U%C[!#F8D!sV$\!z{&\Q!}U0!sY,|!sY4!%&R%C]!#?#3CM!#F8]jp+01kO5SC!$E\=QC^O4SC_O!#?';J!#F8M!$EXE!sK$!#:3%`!#F8=!%gC@!yE&!#F8D!t`4C`!#9p=!%g?W!tZ$O3SCa!#9n2aO!#F8B!z#%!%,L%Cb!#F8^!#dU>k!#dUQl!#?EHl!x8&!#?BO!t&%!#??@l!#??Jm!twI!-;]&!xi=!tw6m!tw4!#?oK!-:V$C!$KQ2C!$KQGlO4SC!#dh%Cd!#?o3!vM6m!vMKn!vMIn!vMWn!vM]!%TA$C!,eY2Ce!vMGmO4SC!%41%C!,e\-!#6u0!#C<Gm!u?%5SCgO4SChO1SC!#ie%C!,eD:!sL%!,eD%C!,eD:!sw%kO2SC!,eD<!sq%!,eD%C!,eDG!s~%!%,n%C!,eDG!sY%!$MD%C!%iV7C!+OU%C!,eDG!sw%!%j%%C!,eDG!sY%!$Mb%C!,eDG!sY%!#d7%C!,eDG!sY%!$Mb%C!,eDG!sY%!$Mb%C!,eDG!sY%!#fq%C!,eDG!sY%!#fq%C!,eDG!sY%!$Mb%C!,eDG!sY%!#fS%C!,eDG!sY%!#fS%C!,eDDC!,eD/C!,eD`!tK%!#gE%C!,eDT!sf%{O3SC!#f|%C!,eDD!sV%!'iB%C}QC!,eDD!sY%!#fy%C!,eD4Cn!#C<]np+01oO5SD!,eJ>D0O4SD!,eJ<C!,eJMD!,eJFD!,eJ'D!#>,=D!,eJAC!,eJH!t`5D!#:&=D!,eJXC!#`M$D!,eJ2D!,eJD!z#$D!#iJ%D!,eJ_!#=d5o!#=dI20!#=dG20!#=dU!t&&!#=dV!sa$3SD5!vv35O!#=dD2!{>$!#l9%D6!#=d1!tRM1!tR%7!tR37!tRG1O4SD!%-v%D!%-v&!#3J2!#?6F21p+022O5SD9O4SD:O1SD!#hu%D!/#P8NQ!sL%<!#4?$D<!~_;!sw$=O2SD>!sl1!#?6,!sq%!%j]%D?!#?6F!s~%!%/O%D@!#?6F!sY%!#cl%D!-DK7D!'5:%D=!#?6F!sw%B!u,&B!#?6F!sY%!%/m%DC!#?6F!sY%!$Ix%DD!#?6F!sY%!#aZ%DE!#?6F!sY%!%/m%DF!#?6F!sY%!$JX%DG!#?6F!sY%!#b>%DH!#?6F!sY%!$Hy%DI!#?6F!sY%!#`_%DJ!#?6F!sY%!%/G%DK!#?6CD9!#?6-DK!#?6_!tK%!$LM%DL!#?6S!sf%MO3SD!#cj%DN!#?6C!sV%!#cI%DOQ!}U0!sY,|!sY4!#cI%D!-844D@!#?6\22p+023O5SDQ!#?6>QO4SDRO!#?6:D!#sQL!sr$!u7%!#?6>Q!#?6'S!#?6=R!#?6@!yE%!#?6D!t`4DS!#?6=R!#?6WD9!#9j$T!#9j2TO!#?6B!z#%!#fC%DU!#?6_!#;iK3O4O!#A22!s[D4!s[$!#<2E4O4SD!#h2%DV!#<2/!t<M5!t<K5O4SD!#hm%D!#hm8!#=FG5p+026O5SDXO4SDYO1SD!$Ot%DZ!#=F:!sL$!$Oj%D[!|o;!sw$\O2SD]!sl1!#=F-!sq$!,eU%D!1SKF!s~&!%-}%D!1SLF!sY&!%j-%D!+L}7D!$QV%D\!#=FG!sw$!'kz%Da!#=FG!sY$!#c~%Db!#=FG!sY$!$J~%Dc!#=FG!sY$!#_1%Dd!#=FG!sY$!&M3%De!#=FG!sY$!#\p%Df!#=FG!sY$!%+:%Dg!#=FG!sY$!%i~%Dh!#=FG!sY$!#]V%Di!#=FG!sY$!'g'%Dj!#=FD!1x>/Dj!#=F`!tK$!#\i%Dk!#=FT!sf$lO3SD!$Dr%Dm!#=FD!sV$!%,E%DnQ!}U0!sY,|!sY4!#_#%Do!#=F4_!#=F]6p+027O5SDp!#=F>pO4SDqO!#=F;\!#=FM!-\eE!sK$!#=F%!0vK=!t`$!#=F>!%c{G!t`6D!0vM=!tC4!#=FI!%cw$D!0vN2D!0vNC!z#&!#a[%Dt!#=F^!#;SL7!#;SJ8O4SD!#bm%D!#bm'!#r}=29!#r}'SDvg01=Y!yJBp+02!-q0&1!2qx%f0!#W/B;!yY+w!#s8N2;O4SDxO2SDyO3i211zpB0121f>f0O1!tv%!u=%2SDzp+01VO6i221E!sN$2QD!2ws&Dz!trC:O4SD{!#u+S!s^%|!zG/l!#3D,!#?c3!sY+}O1SD~O2SE!xz$D!$J#$SE1!#4b2NQ!sR$E2O2SE3Q2@QE2!~{&D|O2SE4O2SE5O2SE6!s`,!#?C-!se$7O2SE8!se$7Q2SO2SE9O2SE:!sZ-TQD{O2SE;!t`$!$MJ$SE<O2SE=!sM0!#?@1!uK'E>O2SE?Q2CQE!%_w$SE@O2SEA!uI0!u,%B!t3$!$M|$SECO2SED!t3-!#?T3!t3+EO2SEF!u@$EQ2[O2SEGO2SEH!tq0!#?_1!sd+IO2SEJ!tq$!#RZ$SEKO2SEL!sd1^!sd9!sV$N!sd$!$5?$SEOO2SEP!wz1`!sd9QO2SER!sd$!$s]$SE!wO$T!tJ1d!sd9UO2SEV!sd$!#JH$SEWO2SEX!sd1f!sd9YO2SEZ!sd$!$/=$SE!vY$\!sd1h!sd9]O2SE^!sd$!'Q@$SE_O2SE`!sd1j!sd9aO2SEb!sd$!$im$SE!us$d!sd1l!sd9eO2SEf!sd$!#Bu$SEgO2SEh!w:1n!sd9iO2SEj!sd$!/@5$SEkO2SE!}\$!#@j7!sa&!#34+E!/@>CSEm!uA1s!t[9nO2SEo!t[$!#wX$SEpO2SEq!uA0!%7&A!sq%rO3SEsO2SEt!sv$!%}#$SEuO2SEv!v91!#A,-!s_%wO2SEx!|R$wQ!#3H$!sd$z!s_&!sb,|!sb4{O2SE|!tC$!'|[$SE}O2SE~!#?l,!,6a&SF0Q2!$KuC2;!#A$,DxO!#@k'SF1O2SF!#@q1|!#@q5!v6%2QDy!#7/&SF3Q!#?p5!#BX59!sc%5SF4O4SF5!#@7D!u&'!#@90!+a<=D!'Cu,SF6Q!#iJO:O4O3SF7O3SF8!v%$!#>z&F!#iM&SF9!z<,!#>Y5:O4SF:O2SF;Q2CQF!&W&$SF<O2SF=O2SF>O2SF?O2SF@O2SFAO2SFBO2SFCO2SFDO2SFEO2SFFO2SFGO2SFHO2SFIO2SFJO2SFKO2SFLO2SF!t$$NO2SFOO2SFPO2SFQO2SFRO2SFSO2SFTO2Q1lQE0QE1g01>7SFUp,5gfuel!#Ge$1Fg01>\!s;,O2SFVg01?<SF!,#9$bO2SFX!v+$FQ2!t]$Y!zu'!#Pp%1!%n>$!w?'Z!s/'[!sN'!s\$\g01?dSF]g01@@SF^!t,%f1O3pB0000i232HapB0123SF_QF\QF]!si'!t-+pB1!sF$`Q!to&!w_$aQ!td,x!td,!'L~'SFb!s/'c!t#&!tO&x!tO,!tI'd!tI1y!tI3e!tI'!2xV$KO1O1SFfO2SFg!tV,Ff!tV,DQ2H!s7$SFh!ta,i!s/'j!ta0Ff!ta5k!ta0!sk,!ta'l!ta'!y2$m!v+-L!tT,M!tI,n!s/'o!v+1L!tI5p!v+1M!tI3qf1g01@dSFrg01A>g01Ad!xe'O2QFYeSFsO1SFtQFnf4Q!s3%uQFif7!s3&vQFbf:!s3&wQFZp-0!3+h$BESFxg01BeSFyO1Q12QFyO1g01CQSFzQ13f!zs${g01CoSF|!~?$g01DMSF}g01E1SF~!s;'E\SG0g01F;SG1QG1g01F[SG2g01G;SG3Q!sQ&QG0Q!sG$Q!sB%_SG4!sB:HCSG5!tz%HnSG!#5'$FO2g01IQSG7g01J8SG8Q13Q2GO2SG9O4g01J[SG:O7SG;g01K;SG<!t/7f3O6SG=O7SG>g01K_SG?QG1O1QG;O8g01LA!s],2O2SG@g01Lcf0f2QFrQ1?Q1BO!3'Q$?g01MUf0f2O2Q1BO3dg01NA!u#%f1O3O4SGAi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!yD$7i284__p!s4%8SGB!x6%!#;0'f0O2!wv$GC!s7&!s3$D!yh-7!s+$8SGE!#N~$!#IT8HO4SGFO1SG!#qx$QGGp+01aO3i297__arith!tp$9i2:7__sat33!s7$:i2;!s7&1!s7$;i2<!s7%29!s7$<i2=!s7&7!s7$=i2>!s7&6!s7$>!s='?!s=&8!s7$?!se'@!t/&0!s7$@!t5'A!s=&2!s7$A!t]'B4cstr!s4$BQ!#7I/FVQFXQF[QF_QF`QFaQFcQFdQFeQFgQFjQFkQFlQFmQFoQFpQFqQ!|t$Q!|m$Q!|f$Q!|_-QFxQ!|U/QF{Q!|A&QF}!z?7Q!{{9QG=Q!{y9Q!{t$QG9g01N`SGHg01OGSGI!s<$!#D9$HO2SGJg01OjSGK!#6@$3SGLO4Q!{z%MO7Q!{O+MO8QG@QG!vN%4!s+$5!s+$6!z4%!z+'N!z++f1!30x%!#TL%Cf1!#4h2!y~+Of0!#52%GG!y_/!t0$!y#%:!x/%!xL%!xi%!s+$>!s2-?!sD-@!sV-A!sh-BO4Q1lQE6QFT!s/$3QE5!x`{QGBQ!|S%@Q2NQ!|<%!+`w<!|a%QO2SGRO2QGPp+01]!u}y!{K~!xn$!{N4g01PHSGS!sA$zQ13f2O2f!s=$fSGT!{'$O4SGU!{t[!#7c84O6SGV!|7CQG7g01QD!s4$JQ!#8y%!3Hf%2SGWO3!|#+X!|#/X!|#Ci2C4__x2!s4$C!|5'Y!vE,15f2Q2@!#\K$2Hf1!#^x$Q2@f1!s9&2!#JG+!|F-C!|L'Z!|L,PO2QGQ!yP+!t^%!|Oy:QFS!s/$8QE9!yd~!yd9Q!y>]!xx>g01QgSG[!y'%O2QG7QGW!xh+\QGV!xk/\!#5lG!xc&!x`/!~n$Rf0O1f1O2f!x]%Q2Rf1O1f!xZ>!xW&T!#3P%]Q2SO2Q!s-$p!&C/$!tL$!#31~!#31~!#31&!xK^!~HG!xA/^!x>/^!x>[!}x&!}r%!}p$!x4E!#c?&G]O2Q2SQG]!x1~!}j&=QFR!s/$;QE<!#@u~!#@uo!x?@!}b%L!}b&9!xG+_QG=!xJ/_!#@PJ`!#GV/2T!#GV&!s4&1!#@P8a!#oP%7!#=j8!#~>$QGbp+01U!#=h~!#=htQGNQ!#C$&2TQGb!u?~!u?$!zk&AQFQ!s/$?QE@!uS}`Q!x'+A!x'9!$&h$QGcp+01Q!x'~!x'~!x''c!u?~!u?$!x'&DQFP!s/$BQEC!#H,~!#H,$CQG!$zD$QGQp+01M!wl~!wl~!#CM&Q!u?~!u?$!wl&HQFO!s/$FQEG!#8^~!#8^~!#8^0!#R<$XO2SGd!#8a1e!#8a1e!#8aH!#8^0X!#8^/X!#8^8!x8&G!#3V8fQ2[O2QGfp+01I!#OE~!#OE{!#Wj~!#Wj1!x3$!xD%[O2!x;+g!x8/g!x8Rf1!#N0%[!#N%,[!x8=2XQGf!wy~!wy$!}J&LQFN!s/$JQEK!#;=~!#;=&!$##5!ze$!$<0$QGhp+01E!#;=~!#;=~!#;=$h!u?~!u?$!x'&PQFM!s/$NQEO!x'~!x',^!x'9!$@Z$QGip+01A!x'~!x'~!x''i!u?~!u?$!x'&TQFL!s/$RQES!#@B~!#@B&!$/e5!x'$!$E+$QGjf|!#8l~!#8l~!#8l~!#8l0HQ!#iN%JQGKQ2ZO1!#`:,k!#8t-k!#OiJl!#i;4c!#i;,c!#Oi8m!#CF+j!x+~!zm+XQFK!s/$VQEW!#3r~!#3r'd!zm9!$1X$QGnfx!#3o~!#3o~!#3o$n!u<~!w}+\QFJ!s/$ZQE[!w}~!w},f!w}9!%-V$QGoft!w}~!w}~!w}'o!u<~!w}+`QFI!s/$^QE_!w}~!w},h!w}9!%qL$QGpfp!w}~!w}~!w}'p!u<~!w}+dQFH!s/$bQEc!w}~!w},j!w}9!%7$$QGqfl!w}~!w}~!w}'q!u<~!w}+hQFG!s/$fQEg!w}~!w},l!w}9!%;L$QGrfh!w}~!w}~!w}'r!u<~!w}+lQFF!s/$jQEk!#Gh~!#Gh'n!w}9!%?p$QGsfd!w}~!w}xlQ!#Dx-s!u<~!w}+mQFEf!#rw$qQFD!s/$oQEp!}/~!}/,s!x09!$aj$QGtf\!}/~!}/~!}/'t!u<~!x0+vQFC!s/$tQEu!}/~!}/+!$T%B!x2$uO3SG!-nV$QGvfX!#R'~!#R'~!#R'~!#R'?w!#R'/wO7SGx!#R-+w!#c|UCf0!$qD%SGy!#R-%yO2SGz!#i<;FQGv!x/~!{&+zQFB!s/$xQEy!{&~!{&&@!$[50!zk%{Q!$<$${fT!#3|~!#3|vYQ!$7o-{O!$7o${fT!$,$~F2QFA!w{$~QF1!s/$|QE}!}I~!}Lt>!$7;1;!|dIi2D4__p!$=-$D!tg,15QGCf2O2Q!$M%6!s+$Df!%gr,G!/a5Jp+02!,A~$G|!$D0<IO4SG!2/L,SG~Q2C!t#1!{Q$H!~f%QH0fP!$8E~!$8Ew!xstx!xs2!#6YJ!xk6y!xk%z!xk>G~!}]&H0!wH~!}Z$F0!wM~!wM&!s%-g01RJQFyg01Rjg01SV!s;%T?SH1!s1&hSH2Q!s%$g01U!4lk$H3O1O!s6$f!sL%VO!s-%W0!$Gj%Q!sf$QH3O2O3O!sA$NO2!xq'O3!$>:+S!|e$!s+-!$JL$3O2f5Q!$JG'f2!sJ'!s8%f5!s64!s^%5O2O4O4O4f1!sXJ4!sX'!zLBg01X:!$$qU!$J{$W!vN$X^!$K3,JO1!#{h'O6SH4!{7+!$Lyg7O6!so;!t9-GXO8!|Y-!$'bn!$'W$!ue%J!u`+!t};8O6!$N$1O8!$C#Hi2E4__x3!s4$Ei2F4__x4!s4$Fi2G4__x5!s4$G!~e:!s%/6Q13f2f4!zr$YESH5!~x%Q15f6!sE&3f5O3Q!s@+2@f!%$H%f3O!%4/2@Q2Xf5O2f!/'`$f!$rm%!z4$!#nV+!s+/!$Dm0E!s+$F!s+$G!#:42!$-37IO4SH6!$-3$!$uF'G!%g#%G!%g#'30QH6!$@P6IO4QG}QG|f>fQp+01JO!#4O$!#5Eq!$ij$!#@#%3QF@f0!s1$6QF?f:!s1$8QF>f6!s1$9QF=f2!s1$;QF<!#RJ~!#RJ&!$sv5HO4SH!,-g$QH7f?!#RJ~!#RJ~@Q2TQH7!u<~2B!#6S$!s$Q!$}:0!%Ki4F4O4SH8O1SH!',v%H!4:f72NQ!sL%!'l`%H:!%>v9!sw%;O2SH<!sl1!%30,!sq%!'kL%H=!%KMF!s~%!'kL%H!'kL7!%KM2!sY%!'1J%H!'kL7H!%dZ%H!'nL5!%KM4!sw%!'1_%H@!%KMF!sY%!%cA%H!'kj8^!sY7!'kj%H!46w8`!sY7!%b{%HC!%KMF!sY%!%b{%H!'kj8f!sY7!%b{%H!,2]8h!sY7!%b{%H!%b{8j!sY7!%b{%H!%b{8l!sY7!%b{%H!&F;8n!sY7!%b{%HI!%KMCF!'mS/HI!%KM_!tK%!%cm%H!+M=D!%IK2!sf%KO3SH!${a%HL!%KMC!sV%M!z{&MQ!}U0!sY,|!sY4!%bx%H!1%/4H>!%KM]:p+02;O5SHO!%KM=HOO4SHPO!%KM:H;!%KML!t7$!u7$!%KM=HO!%Dr&HQ!%B~<!t`$!%J0,!%2&F!tN6HQ!%2$<!t13!%K;IF4O4O3SHR!%K;1HRO!%K;B!ym%!&J-%H!&J-&!s$Uei2H3HinpB212Hi2I3HagpB012Ii2J3O2!#Dk$Jf1f0O2n20!uo%1012!ux&i2K1H!sK$Ki2L3O2!#ES$L!sX+1!sX3!sS'M3O2!#F6$M!sSEN3O2!#Wg$N!sSEO3O2!$~S$O!sS'1!sS<P3O2!s3%P!t$EQ3O19!s3$Q!sSER3O1!#H?$R!sSES3O1!#IJ$S!sSET3O1!#I}$T!sSEU3O1!x5%U!sSEV3O1!x0%V!sSEW3O1!x0%W!sSEX3O1!x0%X!sSEY3O1!x0%Y!sSEZ3O1!s3%Z!sSE[2O!x/%[!sRE\2O!x-%\!sRE]2O!x,%]!sRE^2O!x+%^!sRE_2O!x'%_!sRE`2O!x&%`!sREa2O!x%%a!sREb2O!x$%b!sREc2O!x#%c!sR=Q20eQ1lQ21Q2>fG!s1$2Q2=fC!s1$3Q2<f?!s1$4Q2;f;!s1$5Q2:!s/$@!%>F$YbSHT!#:Y1mO4!#;;%vO1SHUg01[:SHV!sJ-3>O3SHW!#7S$g01\W!#<=%!ss2fT!sr+!#?L$!+<3'!su/fU!#8F&f7O3Q!t@$]2QHWf0f2O1!vU&2!#OO$27Q29f3f2!#Ip4lQ1oQ1}QFrQ13Q1nO!5OH$pQ1|g01]!5RiAfTQ1mQ!5Oy%0g01^nSHX!v:5Q!s;2fTO4SHYO3SHZ!#B-&?Q2r!5Md%2!s1$!-H\$SH[O3SH!%P$$6g01`FSH]Q10O1g01`hSH^!#=^6!wX&!sC8!w$%SH_O3SH!%PC$6Q!sz&!sX&!#=,2!su0!sC2!su'aO3SHb!uE'0g01b?SHc!#<w>1mO4SHdO3Q!sN2:O3SHeO3SHf!tn1g01b\SHgg01c@!sY-O2SHhQ10!so1O2SHig01c`SHj!uH64QHgQ!s^&iQ!sI2!uN$4SHkO3SH!xQ%!5YF$g01e7SHm!y2Ag01fOSHn!tB/uO3O5Q!s`CQ!s[02!s[$SHoO3SHpO2SHqO2SHrO2SHsO2SHtO!%=Y$0QHYO2SHuQ1lQH\QHt!%=p%H[!{<%H`QHsQFr!xZ,_!s?&bQHr!s?0a!s?&fQHq!t''e!s:&lQHp!sS0k!tO&!5\\%HoO!|w17!|0$qQ1{!sf$!{X+3Q1~Q2UO3SHv!s:,26Q2VO3SHw!xh'hQHd!y%&x!sN-8Q2!|P$y!s:-\!}262]O3SHz!sL-h!sL7iO3SH{!sL-!yG6Q2!x{$|!sL-n!sL7!wr$}!sL-p!sL7qO3SH~Q!5G$'3BQ31!#5,&SI0O2SI1O2SI2O2SI3O2SI4O2SI5O2SI6O2SI7O2SI8O2Q!xc&vQI8!#4y%2U!wu&wQI7!s:'V!s:&xQI6!x1$hQ3:!s:&yQI5!sN'Y!s:&zQI4!s:']!s:&{QI3!s:'i!s:&|QI2!s:'k!s:&}QI1!s:'o!s:&~QI0!s:'qO2Q3!s\'3!#7X$000!#7I2!#7M'tQ1z!sT&1s!#7M%vQ1yf!t4'1x!z61i2d2HlpB012d!s+$3i2e3Hsw!s3$ei2f3Hf!s@%f!#;y'0!#<M:g3Hsr!s3$g!sSEh2H!%j<$h!sREi4Hout!s4$i!sTEj4Hms!#JG$j!#>RDk3Hf!u'%k!sSEl3Hok!s3$l!sSEm2Hm!s2$m!sREn2bs!s2$ni2o1!u3%oo").
Qed.

(** A round's input: [k] zeros pending at [in]'s start (x.pos and the skip as they were). *)
Lemma wc_zin : forall (g : G) k, wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 -> 0 <= k <= g_size g ->
  let g2 := set_src (SrcIn 0) (set_ain k g) in
  wc_ok g2 /\ obound g2 <= obound g + DW * k /\ hblk (Some g2) = hblk (Some g) /\ wkeep g g2
  /\ x_pos (g_x g2) = x_pos (g_x g) /\ s_ain (g_strm g2) = k /\ g_size g2 = g_size g /\ skp g2 = skp g.
Proof.
  intros g k Hw Hs Ha Hk g2.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (O22 Hs) as Hin. rewrite Hm in Hin. cbn in Hin.
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *; unfold g2; cbn -[POS_MAX]; repeat split; try assumption; lia|].
    split; [split; [intros E; exfalso; exact (Hs E) | exact (proj2 Hfr)]|].
    split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split; [split; [exact (Z.le_refl 0) | intros _; unfold src_room, g2; cbn -[POS_MAX]; lia]|].
    split; [exact Hfd | exact Hsw].
  - split.
    { assert (E2 : obound g2
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * k
                      else k) + DW * skp g) by reflexivity.
      assert (E0 : obound g
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * 0
                      else 0) + DW * skp g) by (unfold MWCompTop.obound; rewrite Ha; reflexivity).
      rewrite E2, E0. pose proof DW_pos. destruct (g_direct g =? 0); cbv iota; nia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g2; repeat split; auto|]. split; [reflexivity|]. split; [reflexivity|].
    split; reflexivity.
Qed.

(** A round's end: the [k] zeros consumed go to x.pos and come off the skip (the ghost seek follows). *)
Lemma wc_zout : forall (g : G) k, wc_ok g -> s_ain (g_strm g) = 0 -> 0 <= k <= g_skip g ->
  x_pos (g_x g) + g_skip g <= POS_MAX ->
  let g4 := set_skip14 (g_skip g - k) (set_pos (x_pos (g_x g) + k) g) in
  wc_ok g4 /\ obound g4 + DW * k = obound g /\ hblk (Some g4) = hblk (Some g) /\ skeep g g4
  /\ x_pos (g_x g4) = x_pos (g_x g) + k /\ s_ain (g_strm g4) = 0 /\ g_size g4 = g_size g
  /\ g_skip g4 = g_skip g - k /\ skp g4 = g_skip g - k.
Proof.
  intros g k Hw Ha Hk Hp g4.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (skp_law g Hok) as Hsk.
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  assert (Hsk4 : skp g4 = g_skip g - k).
  { unfold skp, g4, set_skip14. cbn [g_seek g_skip set_seek set_skip set_pos set_x].
    destruct (Z.eqb_spec (g_skip g - k) 0) as [E|E]; cbn; lia. }
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int, POS_MAX in *; unfold g4, set_skip14; cbn; repeat split; try assumption; try lia|].
    split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split; [exact Hsr|]. split; [exact Hfd | exact Hsw].
  - split.
    { pose proof (obound_skp gfuel dbud HB0 DW g g4 eq_refl eq_refl eq_refl eq_refl eq_refl) as E.
      rewrite Hsk4, Hsk, Z.mul_sub_distr_l in E. lia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g4, set_skip14; repeat split; auto|]. split; [reflexivity|]. split; [exact Ha|].
    split; [reflexivity|]. split; [reflexivity | exact Hsk4].
Qed.

(** The loop, from any round; it never fails (its gz_comp runs past gz_init). *)
(** wr_api's slot 3, next_in in [in] even with no input pending. *)
Definition wsrc (g : G) : Prop := exists off, s_src (g_strm g) = SrcIn off.

Lemma wsrc_adv : forall (g g' : G) a, s_src (g_strm g') = src_adv (s_src (g_strm g)) a -> wsrc g -> wsrc g'.
Proof. intros g g' a E [off Ho]. rewrite Ho in E. exists (off + a). exact E. Qed.

Lemma wsrc_eq : forall (g g' : G), s_src (g_strm g') = s_src (g_strm g) -> wsrc g -> wsrc g'.
Proof. intros g g' E [off Ho]. exists off. rewrite E. exact Ho. Qed.

(** zlib 1.4: the zeros' loop leaves next_in in [in] (each round sets it there). *)
Lemma mw_zero_loop_s : forall (n : nat) Y (g : G) s0 C first,
  wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 -> x_pos (g_x g) + g_skip g <= POS_MAX ->
  g_skip g + 8 <= 8 * Z.of_nat n ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_zero_loop gops gfuel n g first)
        (fun r s mo => (zero_post Y g s0 C r s mo /\ snd r = 0) /\ wsrc (fst r)).
Proof.
  induction n as [|n IH]; intros Y g s0 C first Hw Hs Ha Hp Hn H0 HC HW.
  { exfalso. pose proof Hw as (_ & Hok & _). destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                                 & _ & Hsk & _). cbn in Hn. lia. }
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (skp_law g Hok) as Hsk.
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  assert (Hs8 : 8 <= g_size g) by lia.
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof DW_pos as HDW.
  cbn [gz_zero_loop]. cbn [gbind gret gunr gzops]. cbv zeta.
  set (k := if g_size g >? g_skip g then g_skip g else g_size g).
  assert (Hk : 0 <= k <= g_skip g /\ k <= g_size g /\ (g_skip g - k <> 0 -> k = g_size g)).
  { unfold k. destruct (Z.gtb_spec (g_size g) (g_skip g)); lia. }
  destruct Hk as (Hka & Hkb & Hkc).
  set (g1 := if first then set_inb (lput (b_data (g_in g)) 0 (zrep k 0)) g else g).
  assert (Hg1 : wc_ok g1 /\ obound g1 = obound g /\ hblk (Some g1) = hblk (Some g) /\ wkeep g g1
                /\ x_pos (g_x g1) = x_pos (g_x g) /\ s_ain (g_strm g1) = 0 /\ g_size g1 = g_size g).
  { unfold g1. destruct first; cbv iota.
    - apply wc_set_inb; [exact Hw | exact Ha|]. apply (mw_lput_len gfuel); [lia|]. rewrite zlen_zrep by lia.
      rewrite Hm in O22. cbn in O22. rewrite (O22 Hs). lia.
    - split; [exact Hw|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply wkeep_refl|].
      split; [reflexivity|]. split; [exact Ha | reflexivity]. }
  destruct Hg1 as (Hw1 & Hob1 & Hb1 & Hk1 & Hp1 & Ha1 & Hs1).
  assert (Esk1 : g_skip g1 = g_skip g) by (destruct Hk1 as (_ & _ & _ & _ & _ & _ & _ & _ & E & _); exact E).
  assert (Esk1' : skp g1 = skp g)
    by (rewrite (skp_law g1 (proj1 (proj2 Hw1))), Hsk; exact Esk1).
  destruct (wc_zin g1 k Hw1 ltac:(lia) Ha1 ltac:(lia)) as (Hw2 & Hob2 & Hb2 & Hk2 & Hp2 & Ha2 & Hs2 & Hsp2).
  set (g2 := set_src (SrcIn 0) (set_ain k g1)) in *.
  assert (Hfd2 : g_fd g2 = g_fd g)
    by (destruct Hk1 as (_ & _ & A & _); destruct Hk2 as (_ & _ & B & _); congruence).
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_gz_comp_sk Y g2 s0 (C + DW * k) Z_NO_FLUSH Hw2 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) ltac:(lia)).
      + rewrite Hfd2. exact H0.
      + rewrite Hfd2. change (fcost FK Z_NO_FLUSH) with 0. change (rsv Z_NO_FLUSH) with 0. nia.
      + rewrite Hsp2, Esk1', Hsk. nia.
    - intros s mo [-> Ho]. split; [reflexivity|]. rewrite Hb2, Hb1. exact Ho. }
  intros [g3 r3]. apply mspec_pointwise.
  intros s1 mo1 (Ho3 & Hw3 & Hk3 & H03 & HC3 & Hr3 & Ha3 & Hf3 & Hsc3 & Hm3). cbn [fst snd] in *.
  rewrite Hfd2 in H03, HC3, Hm3.
  pose proof Hk3 as (_ & _ & Efd3 & _ & _ & _ & _ & _ & Esk3 & Ese3 & Ep3 & Es3).
  rewrite Hfd2 in Efd3.
  assert (Hk13 : wkeep g g3) by exact (wkeep_trans g g2 g3 (wkeep_trans g g1 g2 Hk1 Hk2) (wkeep_comp g2 g3 Hk3)).
  assert (Esk3' : g_skip g3 = g_skip g) by (destruct Hk13 as (_ & _ & _ & _ & _ & _ & _ & _ & E & _); exact E).
  assert (Ep3' : x_pos (g_x g3) = x_pos (g_x g)) by (rewrite Ep3, Hp2, Hp1; reflexivity).
  destruct Hr3 as [Er|Er]; subst r3.
  2:{ (* gz_comp past gz_init does not fail *)
      exfalso. pose proof (Hf3 eq_refl) as Z2. rewrite Hs2, Hs1 in Z2. exact (Hs Z2). }
  rewrite Ha3, Z.sub_0_r. change (0 =? -1) with false. cbv iota.
  destruct (wc_zout g3 k Hw3 Ha3 ltac:(lia) ltac:(rewrite Ep3', Esk3'; exact Hp))
    as (Hw4 & Hob4 & Hb4 & Hk4 & Hp4 & Ha4 & Hs4 & Esk4 & Hsp4).
  set (g4 := set_skip14 (g_skip g3 - k) (set_pos (x_pos (g_x g3) + k) g3)) in *.
  assert (Hs3 : g_size g3 = g_size g) by (rewrite (Es3 ltac:(rewrite Hs2, Hs1; exact Hs)), Hs2, Hs1; reflexivity).
  assert (Hkk : skeep g g4) by exact (zkeep_trans g g3 g4 (zkeep_w g g3 Hk13) Hk4).
  assert (Efd4 : g_fd g4 = g_fd g) by (destruct Hkk as (_ & _ & E & _); exact E).
  destruct (Z.eqb_spec (g_skip g4) 0) as [E4|N4].
  - (* the skip is done *)
    apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
    split; [| exists (0 + s_ain (g_strm g2)); change (s_src (g_strm g3) = SrcIn (0 + s_ain (g_strm g2)));
              rewrite Hsc3; reflexivity].
    split; [|reflexivity]. unfold zero_post. cbn [fst snd].
    split; [rewrite Hb4; exact Ho3|]. split; [exact Hw4|]. split; [exact Hkk|]. split; [exact H03|].
    split; [lia|]. split; [left; reflexivity|]. split; [exact Ha4|].
    split.
    { intros _. split; [rewrite Hp4, Ep3', Hsk; rewrite Esk4, Esk3' in E4; lia|]. split; [exact E4|].
      destruct Hw4 as (_ & Hok4 & _). destruct Hok4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                         & Hse4 & _).
      rewrite Hse4, E4. reflexivity. }
    split; [rewrite Hp4, Ep3'; lia|]. split; [rewrite Hp4, Ep3', Hsp4, Esk3', Hsk; lia | exact Hm3].
  - (* more zeros: the next round *)
    eapply mspec_conseq.
    { apply (IH Y g4 s1 C false Hw4).
      - rewrite Hs4, Hs3. exact Hs.
      - exact Ha4.
      - rewrite Hp4, Esk4, Ep3', Esk3'. lia.
      - rewrite Esk4, Esk3'. assert (Ek : k = g_size g) by (apply Hkc; rewrite <- Esk3', <- Esk4; exact N4). lia.
      - rewrite Efd4. exact H03.
      - rewrite Efd4. lia.
      - exact HW. }
    + intros s mo [-> ->]. split; [reflexivity|]. rewrite Hb4. exact Ho3.
    + intros r s mo [[(Ho & Hwr & Hkr & H0r & HCr & Hrr & Har & Hxr & Hpr & Hpr2 & Hmr) Hr0] Hws0].
      rewrite Efd4 in H0r, HCr, Hmr.
      split; [|exact Hws0].
      split; [|exact Hr0].
      split; [exact Ho|]. split; [exact Hwr|]. split; [exact (zkeep_trans g g4 _ Hkk Hkr)|].
      split; [exact H0r|]. split; [exact HCr|]. split; [exact Hrr|]. split; [exact Har|].
      split; [intros E; destruct (Hxr E) as (X1 & X2 & X3); split; [|split; [exact X2 | exact X3]];
              rewrite X1, Hsp4, Hp4, Ep3', Esk3', Hsk; lia|].
      split; [rewrite Hp4, Ep3' in Hpr; lia|].
      split; [rewrite Hsp4, Hp4, Ep3', Esk3' in Hpr2; rewrite Hsk; lia | exact (wmove_trans _ _ _ _ Hm3 Hmr)].
Qed.

Lemma mw_zero_loop : forall (n : nat) Y (g : G) s0 C first,
  wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 -> x_pos (g_x g) + g_skip g <= POS_MAX ->
  g_skip g + 8 <= 8 * Z.of_nat n ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_zero_loop gops gfuel n g first)
        (fun r s mo => zero_post Y g s0 C r s mo /\ snd r = 0).
Proof.
  intros n Y g s0 C first Hw Hs Ha Hp Hn H0 HC HW.
  eapply mspec_conseq; [apply (mw_zero_loop_s n Y g s0 C first Hw Hs Ha Hp Hn H0 HC HW)| intros s mo H; exact H|].
  intros r s mo [H _]. exact H.
Qed.

(** gz_zero: gz_init when nothing is allocated, the pending input compressed, then the loop.  zlib 1.4: next_in in
    [in] before, so after. *)
Lemma mw_gz_zero_s : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + g_skip g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_zero gops gfuel g)
        (fun r s mo => zero_post Y g s0 C r s mo /\ (wsrc g -> wsrc (fst r))).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (skp_law g Hok) as Hsk.
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof DW_pos as HDW.
  unfold gz_zero. cbn [gbind gret gunr gzops].
  eapply mspec_bind; [apply (mw_init_step Y g s0 Hw H0)|].
  intros [g0 r0]. apply mspec_pointwise.
  intros s1 mo1 (Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0). cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & _).
  assert (Hsk0 : skp g0 = skp g) by (unfold skp; rewrite Esk0, Ese0; reflexivity).
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [| exact (wsrc_eq g g0 Hsi0)].
      unfold zero_post. cbn [fst snd].
      split; [exact Ho1|]. split; [exact Hw0|]. split; [exact (zkeep_w g g0 (wkeep_comp g g0 Hk0))|].
      split; [exact H01|]. split; [lia|]. split; [right; reflexivity|]. split; [exact (Ha0 eq_refl)|].
      split; [intros E; discriminate E|].
      split; [rewrite Ep0; lia | split; [rewrite Ep0, Hsk0; lia | exact Hm0]]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  (* the pending input first *)
  eapply mspec_bind with (Q1 := fun p s mo =>
      (snd p = -1 /\ zero_post Y g s0 C p s mo /\ (wsrc g -> wsrc (fst p)))
      \/ (snd p = 0 /\ own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p) /\ comp_keep g (fst p)
          /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = 0 /\ wr_roomb s (g_fd g) 0 = true
          /\ flen s (g_fd g) + obound (fst p) <= C /\ wmove (g_fd g) s0 s)).
  { destruct (Z.eqb_spec (s_ain (g_strm g0)) 0) as [Ea|Na].
    - cbn [negb]. apply mspec_ret. intros s mo [-> ->]. right. cbn [fst snd].
      split; [reflexivity|]. split; [exact Ho1|]. split; [exact Hw0|]. split; [exact Hk0|]. split; [exact Hsz0|].
      split; [exact Ea|]. split; [exact H01|]. split; [lia | exact Hm0].
    - cbn [negb]. eapply mspec_conseq.
      { apply (mw_gz_comp Y g0 s1 C Z_NO_FLUSH Hw0 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) ltac:(lia)).
        - rewrite Efd0. exact H01.
        - rewrite Efd0. change (fcost FK Z_NO_FLUSH) with 0. change (rsv Z_NO_FLUSH) with 0. lia.
        - lia. }
      + intros s mo [-> ->]. split; [reflexivity | exact Ho1].
      + intros [g1 r1] s mo (Ho & Hw1 & Hk1 & H0' & HC' & Hr1 & Ha1 & Hf1 & Hsc1 & Hm1). cbn [fst snd] in *.
        rewrite Efd0 in H0', HC', Hm1.
        pose proof Hk1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Es1).
        destruct Hr1 as [Er1|Er1]; subst r1.
        * right. cbn [fst snd]. split; [reflexivity|]. split; [exact Ho|]. split; [exact Hw1|].
          split; [exact (comp_keep_trans g g0 g1 Hk0 Hk1)|]. split; [rewrite (Es1 Hsz0); exact Hsz0|].
          split; [exact Ha1|]. split; [exact H0'|]. split; [lia | exact (wmove_trans _ _ _ _ Hm0 Hm1)].
        * exfalso. pose proof (Hf1 eq_refl) as Z2. exact (Hsz0 Z2). }
  intros [g1 r1]. apply mspec_pointwise. intros s2 mo2 Hcase.
  destruct Hcase as [[Er1 [Hpost Hws1]]|[Er1 (Ho2 & Hw1 & Hk1 & Hsz1 & Ha1 & H02 & HC2 & Hm2)]]; cbn [fst snd] in *;
    subst r1.
  { change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->]. exact (conj Hpost Hws1). }
  change (0 =? -1) with false. cbv iota.
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esk1 & Ese1 & Ep1 & _).
  assert (Hsk1 : skp g1 = skp g) by (unfold skp; rewrite Esk1, Ese1; reflexivity).
  pose proof (skp_law g1 (proj1 (proj2 Hw1))) as Hsk1'.
  eapply mspec_conseq.
  { apply (mw_zero_loop_s gfuel Y g1 s2 C true Hw1 Hsz1 Ha1 ltac:(rewrite Ep1, Esk1; exact Hp)).
    - rewrite Esk1. unfold POS_MAX in *. lia.
    - rewrite Efd1. exact H02.
    - rewrite Efd1. exact HC2.
    - exact HW. }
  - intros s mo [-> ->]. split; [reflexivity | exact Ho2].
  - intros r s mo [[(Ho & Hwr & Hkr & H0r & HCr & Hrr & Har & Hxr & Hpr & Hpr2 & Hmr) Hr0] Hws].
    rewrite Efd1 in H0r, HCr, Hmr.
    split; [| intros _; exact Hws].
    split; [exact Ho|]. split; [exact Hwr|].
    split; [exact (zkeep_trans g g1 _ (zkeep_w g g1 (wkeep_comp g g1 Hk1)) Hkr)|].
    split; [exact H0r|]. split; [exact HCr|]. split; [exact Hrr|]. split; [exact Har|].
    split; [intros E; destruct (Hxr E) as (X1 & X2 & X3); split; [rewrite X1, Ep1, Hsk1; reflexivity | split; assumption]|].
    split; [rewrite Ep1 in Hpr; exact Hpr|].
    split; [rewrite Ep1, Hsk1 in Hpr2; exact Hpr2 | exact (wmove_trans _ _ _ _ Hm2 Hmr)].
Qed.

Lemma mw_gz_zero : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + g_skip g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_zero gops gfuel g)
        (zero_post Y g s0 C).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  eapply mspec_conseq; [apply (mw_gz_zero_s Y g s0 C Hw Hp Ha31 H0 HC HW)| intros s mo H; exact H|].
  intros r s mo [H _]. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* A pending seek                                                            *)
(* ------------------------------------------------------------------------- *)

(** gz_seek_pending's post: [wc_ok] and the cap, 0 or -1, no skip pending on 0 (-1 only from gz_init, with the skip
    as it was), x.pos not lowered and x.pos plus the pending skip not raised; no input pending, or the handle as it
    was (no skip was pending). *)
Definition seek_post (Y : list bptr) (g : G) (s0 : GSt) (C : Z) (r : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ skeep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ (snd r = 0 \/ snd r = -1) /\ (snd r = 0 -> g_seek (fst r) = 0 /\ g_skip (fst r) = 0)
  /\ x_pos (g_x g) <= x_pos (g_x (fst r)) /\ x_pos (g_x (fst r)) + skp (fst r) <= x_pos (g_x g) + skp g
  /\ (s_ain (g_strm (fst r)) = 0 \/ fst r = g) /\ wmove (g_fd g) s0 s.

Lemma mw_seek_pending_s : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + skp g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_seek_pending gops gfuel g)
        (fun r s mo => seek_post Y g s0 C r s mo /\ (wsrc g -> wsrc (fst r))).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (skp_law g Hok) as Hsk.
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  unfold gz_seek_pending.
  destruct (Z.eqb_spec (g_skip g) 0) as [Es|Ns]; cbn [negb].
  - cbn [gret gzops]. apply mspec_ret. intros s mo [-> Ho]. cbn [fst snd].
    split; [| intros H; exact H].
    unfold seek_post. cbn [fst snd].
    split; [exact Ho|]. split; [exact Hw|]. split; [repeat split; auto|]. split; [exact H0|]. split; [exact HC|].
    split; [left; reflexivity|].
    split; [intros _; split; [rewrite O17; destruct (Z.eqb_spec (g_skip g) 0); [reflexivity | lia] | exact Es]|].
    split; [lia|]. split; [lia|].
    split; [right; reflexivity | apply wmove_refl].
  - eapply mspec_conseq.
    { apply (mw_gz_zero_s Y g s0 C Hw ltac:(rewrite <- Hsk; exact Hp) Ha31 H0 HC HW). }
    + intros s mo [-> Ho]. split; [reflexivity | exact Ho].
    + intros r s mo [(Ho & Hwr & Hkr & H0r & HCr & Hrr & Har & Hxr & Hpr & Hpr2 & Hmr) Hws]. split; [| exact Hws].
      unfold seek_post.
      split; [exact Ho|]. split; [exact Hwr|]. split; [exact Hkr|].
      split; [exact H0r|]. split; [exact HCr|]. split; [exact Hrr|].
      split; [intros E; destruct (Hxr E) as (_ & X2 & X3); split; [exact X3 | exact X2]|].
      split; [exact Hpr|]. split; [exact Hpr2|]. split; [left; exact Har | exact Hmr].
Qed.

Lemma mw_seek_pending : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + skp g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_seek_pending gops gfuel g)
        (seek_post Y g s0 C).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  eapply mspec_conseq; [apply (mw_seek_pending_s Y g s0 C Hw Hp Ha31 H0 HC HW)| intros s mo H; exact H|].
  intros r s mo [H _]. exact H.
Qed.

End Zero.
