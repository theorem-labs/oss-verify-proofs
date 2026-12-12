(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzOpenKit — U4, on the UBSan image ([usegs]), ported from GzP.GzOpenKit — cell layouts for gz_open's fresh state block (c1)

    A fresh block is [CB n bs]; [mk_cells] cuts it into word cells (C4 / C8 of the bytes they hold) and
    byte runs, so that every later store hits one cell of its width; [rw_cells_recast] trades a cell list
    for another one with the same bytes. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UGzOpenKit () := KReplay.lz_vm "##QYI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzU:UGzOpenKit7go_junk00C!tL+4Init5Logic6eq_indI!sB19Datatypes4list00I45stdpp9bitvector;definitions2bv00K!uS=N02!sD=8positive!sKI3C!ty;3appC!vbjLib3Mem3le4C!w]x3gj0!t$|4!u}u8!t{|!t$z4gj16K!{=A1C!{=@7Z_to_bv!to|2!ur}3!|[>1Z01!sD@2!te|4!uh}56!t%|6!u+}7!w2}80!t%|9!w2z5gj100!t&~4!t&}12!t&~!w6~!#43z5gj13!u-~4!y>~4!y>~5!y>~6!v2~6!v2~6!zB~76I!#Fw62eq!#F2-!s@21C46Stdlib5Lists4List9app_assoc!t|kLib5Cells;cells_bytes!#@CA2I!tKs4cell00K!s~y5!uF<3nat!#Ik-!sE71!tdz2!s~z1!{/y9go_merged!t-y7go_full".
Open Scope Z_scope.

Lemma le4_le_bytes_to_word : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le4, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 (bytes_le_to_Z bs)) with ((bytes_le_to_Z bs) mod 2^64)%Z.
  rewrite (Z_to_le_bytes_mod 4 _ 64) by lia. rewrite <- L. apply Z_to_le_bytes_of_bytes.
Qed.

(** Byte lists compared through their values (the bit-vector proofs differ after computation). *)
Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab| apply IH; exact Hl].
Qed.

Lemma rw_cells_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Hbs. split; [split; [exact Hwf'| rewrite Hbs; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbs, (cells_bytes_length cs Hwf). exact Hw.
Qed.

(** A cell shape: a 4- or 8-byte word, or a run of [n] bytes. *)
Inductive shp : Type := S4 | S8 | SB (n : nat).

Definition shp_size (s : shp) : nat := match s with S4 => 4 | S8 => 8 | SB n => n end.

Fixpoint shp_total (sh : list shp) : nat := match sh with [] => 0 | s :: sh' => shp_size s + shp_total sh' end.

Fixpoint mk_cells (sh : list shp) (bs : list byte) : list cell :=
  match sh with
  | [] => []
  | s :: sh' =>
      (match s with
       | S4 => C4 (le_bytes_to_word (firstn 4 bs))
       | S8 => C8 (le_bytes_to_word (firstn 8 bs))
       | SB n => CB n (firstn n bs)
       end) :: mk_cells sh' (skipn (shp_size s) bs)
  end.

Lemma mk_cells_ok : forall sh bs, length bs = shp_total sh ->
  cells_wf (mk_cells sh bs) /\ cells_bytes (mk_cells sh bs) = bs.
Proof.
  induction sh as [|s sh IH]; intros bs L.
  - destruct bs; [split; [exact I| reflexivity]| cbn in L; lia].
  - cbn [shp_total] in L. destruct (IH (skipn (shp_size s) bs)) as [W B]; [rewrite length_skipn; lia|].
    cbn [mk_cells cells_wf cells_bytes]. split.
    + split; [| exact W]. destruct s; cbn [cell_wf]; [exact I| exact I|]. rewrite length_firstn. cbn in L. lia.
    + rewrite B. destruct s; cbn [cbytes shp_size].
      * rewrite le4_le_bytes_to_word by (rewrite length_firstn; cbn in L; lia). apply firstn_skipn.
      * rewrite le8_le_bytes_to_word by (rewrite length_firstn; cbn in L; lia). apply firstn_skipn.
      * apply firstn_skipn.
Qed.

Lemma rw_cells_shape : forall m A n bs sh, rw_cells usegs m A [CB n bs] -> shp_total sh = n ->
  rw_cells usegs m A (mk_cells sh bs).
Proof.
  intros m A n bs sh H Hn. pose proof H as [[[Hl _] _] _]. cbn [cell_wf] in Hl.
  destruct (mk_cells_ok sh bs ltac:(lia)) as [W B].
  apply (rw_cells_recast m A _ _ H W). rewrite B. cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
Qed.

(** The bytes of a fresh gz_state that gz_open does not write before the loop, field by field. *)
Record go_junk : Type := mkGJ {
  gj0 : word; gj4 : list byte; gj8 : word; gj16 : word; gj28 : word; gj32 : word; gj48 : word; gj56 : word;
  gj68 : word; gj72 : word; gj80 : list byte; gj96 : word; gj100 : list byte; gj104 : word; gj112 : word;
  gj116 : word; gj128 : word; gj136 : word; gj140 : list byte; gj144 : word; gj152 : word; gj160 : word;
  gj164 : list byte; gj168 : word; gj176 : list byte }.

(** The state block cell by cell: the gz_state head (eof / past as one byte run), the z_stream's public
    part, its private 64 bytes; mode, direct, level and strategy given. *)
Definition go_full (md dir lvl strat : Z) (J : go_junk) : list cell :=
  [C4 (gj0 J); CB 4 (gj4 J); C8 (gj8 J); C8 (gj16 J); C4 (Z_to_bv 64 md); C4 (gj28 J); C8 (gj32 J);
   C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); C8 (gj48 J); C8 (gj56 J); C4 (Z_to_bv 64 dir); C4 (gj68 J);
   C8 (gj72 J); CB 8 (gj80 J); C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); C4 (gj96 J); CB 4 (gj100 J);
   C8 (gj104 J); C4 (gj112 J); C4 (gj116 J); C8 (Z_to_bv 64 0); C8 (gj128 J); C4 (gj136 J); CB 4 (gj140 J);
   C8 (gj144 J); C8 (gj152 J); C4 (gj160 J); CB 4 (gj164 J); C8 (gj168 J); CB 64 (gj176 J)].

Definition go_j0 (J : go_junk) := cells_bytes [C4 (gj0 J); CB 4 (gj4 J); C8 (gj8 J); C8 (gj16 J)].
Definition go_j1 (J : go_junk) := cells_bytes [C4 (gj28 J); C8 (gj32 J)].
Definition go_j2 (J : go_junk) := cells_bytes [C8 (gj48 J); C8 (gj56 J)].
Definition go_j3 (J : go_junk) := cells_bytes [C4 (gj68 J); C8 (gj72 J); CB 8 (gj80 J)].
Definition go_j4 (J : go_junk) := cells_bytes [C4 (gj96 J); CB 4 (gj100 J); C8 (gj104 J); C4 (gj112 J); C4 (gj116 J)].
Definition go_j5 (J : go_junk) :=
  cells_bytes [C8 (gj128 J); C4 (gj136 J); CB 4 (gj140 J); C8 (gj144 J); C8 (gj152 J); C4 (gj160 J);
               CB 4 (gj164 J); C8 (gj168 J); CB 64 (gj176 J)].

(** The same block with the loop's runs merged. *)
Definition go_merged (md dir lvl strat : Z) (J : go_junk) : list cell :=
  [CB 24 (go_j0 J); C4 (Z_to_bv 64 md); CB 12 (go_j1 J); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); CB 16 (go_j2 J);
   C4 (Z_to_bv 64 dir); CB 20 (go_j3 J); C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); CB 24 (go_j4 J);
   C8 (Z_to_bv 64 0); CB 112 (go_j5 J)].

Lemma go_merged_bytes : forall md dir lvl strat J,
  cells_bytes (go_merged md dir lvl strat J) = cells_bytes (go_full md dir lvl strat J).
Proof.
  ltac2:(KReplay.run1z (kr_t_UGzOpenKit ()) [] "#$X=p%1p%2p%3p'2g0000S10Q!s%'g000Ng001nS11g002Jg002jg003MS12g003kS13Q!s%$g004PO1O1O1S14!s,%5O1S16g0055S17Q15g005RS18g006eS19f0!sO%:Q!sE$Q!sK'8?S1;f0O1!s8+9YS1<g00:lS1=!s]'>!s]'<g00<FS1?!s@'@g00=aS1AQ!tS%BO3S1CO3S1DO3S1E!s_'8g00>AS1FQ12Q!uA'Q!u6%O1S1GO1S1Hf4O2S1IO1S1J!tx/!sf&gS1K!tG'L!ta/@BS1M!s@'NQ!tT%OO3!sd+Q1FQ1Hg00A]O2S1PO1S1Q!sD5B;!tj-!s%/G!tv%!s$-2S1RO1S1S!tv1<g00BYS1T!t\'U!s@/D4S1V!s@'W!tv&X!tv4f3O2S1YO1S1Z!u}5EOS1[!sk'\!t,/FjS1]!s@'^!xA+HES1_!xS%!t?$`O3S1a!tD52O2S1bO1S1c!sA3!uf$dO1S1e!t_5I`S1f!tE'g!tE+K;S1h!yr,!tq%LWS1i!sR'j!sl/N3S1k!s@'l!s@/OOS1m!s@'n!u;&oO3S1pO3S1qO3S1r!uE,<Q!xN%s!tx1<g00PkS1t!sp'u!t2/RGS1v!s@'w!u:+ScS1x!u:3U?S1y!sR'z!s@/V[S1{!s@'|!t-/X7S1}!s@'~!t-+YSS20!t-3ZoS21!sR&22!sR+\KS23!x5,24O3S25O3S26O3S27O3S28O3S29O3S2:O3S2;O3S2<!sV&=O3S2>O3S2?O3O3S2@O3S2AO3S2!sF$C!s<%DO3S2EO3S2FO3S2GO3Q16g00]gS2HQ16f0!uN+Q19f!}v%2I!s;';f1!uD-Q1=!sH'J!s;-?!s;'K!sr-!z#$5O2O1S2L!s>-K!sS'M!sh-M!s;'N!s;'!~,+S!sM-T!sM'O!s;-V!s;'P!s;'J!t=-[!sD'Q!sY-]!s;'R!s;'_!u^/!}\+!|G/f!sZ'!t_+h!v:2i!sH'T!s]-k!s;'U!s;-m!s;'V!s;'s!sn-t!sD'W!sY-v!s;'X!s;'x!tM2y!sH'Y!s;-{!s;'Z!sr-}!s;'[!s;&20!sr121!sH'!#4?&23!sH%BO3!s$aS2]O3i201lpB0120Q11Q16!tI'!#:[,Q1DQ!zr%^!zr$Q!zm$!t]'If0O3Q2]O3!sm7!#;#'C!si&_!si7!tC,1O1f0O3!sx>@!s/'B!sx$!suD!s<'J!s~%!t$>!|&+OQ!}c%`!t'M!s/'!}-+B!s8'L!tF'!tLBN!uN-D!uNO!tI>!s/'M!tR1!tT>!|&+XQ!#4k$a!tWq!s/'N!sJ3!#3m,!t{3!u'D!}T+B!u'$!u$~!u$:!sJ'O!u1;!u3>!#?O'aQ!#9/$b!u6~!u6C!s/'P!sS4J!uQ=!uWB!#Af%Q1`!uW&c!uW~!uW^!sA'Q!u`C!ub>_!#64-B!uf$!uc~!ucg!s/'R!ulE!un>!#Es%Q1rQ!#A@$d!um~!ump!sA'!#?]/!sW+!#?f+!v=G!s$'!vE<!#I+/q!vI&e!vI~!vI~!vI=!sW'S!vRO!vT>!#L<'p!vP&f!vP~!vP~!vPF!s8'h!#A?+!s$M!v_<!#O['o!v_&g!v_~!v_~!v_S!s<'T!vhS!vj>n!tT,2>O3!vg~!vg~!vg\!s/'U!vpU!vr>!#V/&2;!#SX%h!vu~!vu~!vue!s/'V!sr4s!w8W!s$%!w><!#Z,%Q2:!w>&i!w>~!w>~!w>~!#Ue'2W!wG]!wI>!#^B-29!wM&j!wM~!wM~!wM~!wM-!s/'X!wV_!wX>!#bV&28!wT&k!wT~!wT~!wT~!wT7!sA'xf!#@HU!s$3!wc<!#fy&27!wc&l!wc~!wc~!wc~!wcD!s<'Y!wlc!wn>!#kO%Q26!wn&m!wn~!wn~!wn~!wnM!s/'Z!wwe!wy=!#p</25!w}&n!w}~!w}~!w}~!w}V!s/'[!x-g!x0>!#u$%Q24!x+&o!x+~!x+~!x+~!x+_!s/'0f!#;$e!s$'!x;<3!#b$0!#rM$S2p!x?~!x?~!x?~!x?j!s3'\!xHk!xJ0g00^A!#;f,!$2M'!#ve/!#v''!#u:'!vy'!#tJ+!wr+!wi4!#qr+!#ov'!w/+!#m{'!#kS'!#hx/!#|L'!$,['!#fO'!#c9/!#_p'!#\@'!#X]'sQ2<!v1E!s$/S2qO2!{20!v5L!z94!v>6!{2=!vG6!zY5!vPB!sW+!vYf!{24!$/h+!#TP&!$/R0!$/A'!$/0'!#BN'!#=\/2Q2p!wNE!s$IQ2qO3eQ2og00^[S2r!t0$!$/]&Q1BO4O6Q2nQ!s@&2!#9}%!s<$m!s<'!tm%!#?E$!s@$l!s@&1~!#DZ%!s<$k!s<'|!#I`%!s<$j!s<'z!#N[%!s<$i!s<'!vA%!#SK$!s@$h!s@'w!#X0%!s<$=!s<'u!#\^%!s<$g!s<'nQ!#`h$!s<$f!s<'l!#dj%!s<$e!s<'j!#ha%!s<$d!s<'!xe&q!s@+?!s@'g!#p-%!s<$c!s<'!$8P&Q2@!s@%b!s@'^!#v2%!s<$A!s<'\!#xy%!s<$a!s<'W!sh$!uD&C!s<'U!#}_%!s<$`!s<'N!sR$D!s<%E!s<'L!$%/%!s<$_!s<'@!sR$F!s<%^!s<'>!$'W%!s<$G!s<'!}l&D!s@'!z[&!s+%:Q1EO3Q2FO3!sV':Q1E!sl+H!$4|$_9S2sg00`VS2tg00a6S2ug00bNS2vg00cfS2wQ!s%gg00dEO1!s$%S2x!s1,y!s1,z!s1,{!s1,|!s1,}Q2sQ2tQ!ts$ddS2~Q!$C\'30!s@%Q2vQ2x!v>&O2S31!sX+f<S32Q!$CW'33!sX&32Q!$CR'34Q1AQ2uO1!}E+1O2!t%'~Q1IO1S35!t:-z!tc+!sF$!$Bz&36!t+-!$Bu&37!t+0!t$1PO1S38!s7-RO1S39!t9-{!t9,32Q!$B='3:!s;-!$B8&3;!t9>YO1S3<!t$-|!u;1!$B8&3=!t$-!$B3&3>!s_-y!|b&O2S3?!vY2!tB1bO1S3@!s7-dO1S3A!sr-}!tS1!$B+&3B!sJ-x!~R&O2S3C!tk-!$B,&3D!sh-!$B$&3E!s;-!$A{&3F!xX4!u%/32!wX&G!tL-w!s%~!s%~!s%t}!}J'!s$kS3H!sKE!s$a!|J1!$G#%!y--v!s81!z&%x!z&%!s_-y!sM032Q!$Fj&!sq-}!sq6!#<}$!sq/!$F]&!sM,3H!#=|%O2!zZ6!s$&S3I!sGA!s$+!ui/!#5t&!#5e&Q!#5T+4!s/'!#5+&!#4i+7!s/'!#4E&!#4='!#3z+;!s/'!#3V&!#3;+!#3/&3?!s/'!~^'!~V+!~;+!~+,!}x'!}l+3F!s/'GQ3I!ug>!s$71O3e!#Fw%2sg00gTf4f3f2f1f0O5!vB$g00i4!s<1O3ei211JpB0121i225strat!s5$2i233lv!$Bh$3i243dir!s3$4i252md!s2$5o").
Qed.

Lemma go_merge : forall m A md dir lvl strat J, rw_cells usegs m A (go_full md dir lvl strat J) ->
  rw_cells usegs m A (go_merged md dir lvl strat J).
Proof.
  intros m A md dir lvl strat J H. pose proof H as [[Hwf _] _].
  apply (rw_cells_recast m A _ _ H); [| apply go_merged_bytes].
  unfold go_full in Hwf. cbn [cells_wf cell_wf] in Hwf.
  unfold go_merged, go_j0, go_j1, go_j2, go_j3, go_j4, go_j5. cbn [cells_wf cell_wf].
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; try exact I; rewrite cells_bytes_length by (cbn [cells_wf cell_wf]; tauto); cbn [cells_size csize];
    lia.
Qed.

Definition go_junk_wf (J : go_junk) : Prop :=
  length (gj4 J) = 4%nat /\ length (gj80 J) = 8%nat /\ length (gj100 J) = 4%nat /\ length (gj140 J) = 4%nat
  /\ length (gj164 J) = 4%nat /\ length (gj176 J) = 64%nat.

Lemma go_unmerge : forall m A md dir lvl strat J, go_junk_wf J -> rw_cells usegs m A (go_merged md dir lvl strat J) ->
  rw_cells usegs m A (go_full md dir lvl strat J).
Proof.
  intros m A md dir lvl strat J Hj H. pose proof H as [[Hwf _] _]. unfold go_junk_wf in Hj.
  apply (rw_cells_recast m A _ _ H); [| symmetry; apply go_merged_bytes].
  unfold go_merged, go_j0, go_j1, go_j2, go_j3, go_j4, go_j5 in Hwf. cbn [cells_wf cell_wf] in Hwf.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with H : length (cells_bytes _) = _ |- _ => cbn [cells_bytes cbytes] in H;
         rewrite ?length_app, ?length_le4, ?length_le8 in H; cbn [length] in H end.
  unfold go_full. cbn [cells_wf cell_wf]. repeat split; try exact I; lia.
Qed.

(** The [k]-th cell replaced by the cells [r]. *)
Fixpoint list_repl {T : Type} (l : list T) (k : nat) (r : list T) : list T :=
  match l, k with
  | [], _ => []
  | x :: l', O => r ++ l'
  | x :: l', S k' => x :: list_repl l' k' r
  end.

(** The [n] cells from the [k]-th merged into one run of their bytes. *)
Definition list_merge (cs : list cell) (k n : nat) : list cell :=
  firstn k cs ++ CB (cells_size (firstn n (skipn k cs))) (cells_bytes (firstn n (skipn k cs))) :: skipn n (skipn k cs).

Lemma rw_cells_merge_at : forall m A cs k n, rw_cells usegs m A cs -> rw_cells usegs m A (list_merge cs k n).
Proof.
  intros m A cs k n H. pose proof H as [[Hwf _] _]. apply (rw_cells_recast m A cs); [exact H| |].
  - unfold list_merge. rewrite <- (firstn_skipn k cs) in Hwf. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
    rewrite <- (firstn_skipn n (skipn k cs)) in W2. apply cells_wf_app in W2. destruct W2 as [W21 W22].
    apply cells_wf_app. split; [exact W1|]. split; [cbn [cell_wf]; apply cells_bytes_length; exact W21| exact W22].
  - unfold list_merge. rewrite cells_bytes_app. cbn [cells_bytes cbytes].
    rewrite <- cells_bytes_app, firstn_skipn, <- cells_bytes_app, firstn_skipn. reflexivity.
Qed.

Lemma rw_cells_repl : forall m A cs k c r, nth_error cs k = Some c -> cells_wf r -> cells_bytes r = cbytes c ->
  rw_cells usegs m A cs -> rw_cells usegs m A (list_repl cs k r).
Proof.
  intros m A cs k c r Hk Hw Hb H. pose proof H as [[Hwf _] _]. apply (rw_cells_recast m A cs); [exact H| |].
  - clear H. revert k Hk Hwf. induction cs as [|x cs IH]; intros k Hk Hwf; [destruct k; discriminate|].
    destruct k as [|k]; cbn in Hk |- *; destruct Hwf as [Hx Hcs].
    + apply cells_wf_app. split; [exact Hw| exact Hcs].
    + split; [exact Hx| exact (IH k Hk Hcs)].
  - clear H Hwf. revert k Hk. induction cs as [|x cs IH]; intros k Hk; [destruct k; discriminate|].
    destruct k as [|k]; cbn in Hk |- *.
    + inversion Hk; subst x. rewrite cells_bytes_app, Hb. reflexivity.
    + rewrite (IH k Hk). reflexivity.
Qed.

Lemma cells_wf_nth : forall cs k c, cells_wf cs -> nth_error cs k = Some c -> cell_wf c.
Proof.
  induction cs as [|x cs IH]; intros k c Hw Hk; [destruct k; discriminate|].
  destruct Hw as [Hx Hcs]. destruct k as [|k]; cbn in Hk; [injection Hk as <-; exact Hx| exact (IH k c Hcs Hk)].
Qed.

(** The [k]-th cell, a byte run, cut along the shape [sh]. *)
Lemma go_shape_at : forall m A cs k n bs sh, nth_error cs k = Some (CB n bs) -> shp_total sh = n ->
  rw_cells usegs m A cs -> rw_cells usegs m A (list_repl cs k (mk_cells sh bs)).
Proof.
  intros m A cs k n bs sh Hk Hn H. pose proof H as [[Hwf _] _].
  pose proof (cells_wf_nth cs k _ Hwf Hk) as L. cbn [cell_wf] in L.
  destruct (mk_cells_ok sh bs ltac:(lia)) as [W B].
  apply (rw_cells_repl m A cs k (CB n bs)); [exact Hk| exact W| exact B| exact H].
Qed.

(** The block as the mode loop leaves it, cut back along the fields. *)
Lemma go_cells_full : forall m A md dir lvl strat j0 j1 j2 j3 j4 j5,
  rw_cells usegs m A [CB 24 j0; C4 (Z_to_bv 64 md); CB 12 j1; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); CB 16 j2;
                      C4 (Z_to_bv 64 dir); CB 20 j3; C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); CB 24 j4;
                      C8 (Z_to_bv 64 0); CB 112 j5] ->
  exists J, rw_cells usegs m A (go_full md dir lvl strat J).
Proof.
  intros m A md dir lvl strat j0 j1 j2 j3 j4 j5 H.
  apply (go_shape_at _ _ _ 12 112 j5 [S8; S4; SB 4; S8; S8; S4; SB 4; S8; SB 64]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 10 24 j4 [S4; SB 4; S8; S4; S4]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 7 20 j3 [S4; S8; SB 8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 5 16 j2 [S8; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 2 12 j1 [S4; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 0 24 j0 [S4; SB 4; S8; S8]) in H; try reflexivity.
  cbn [list_repl app mk_cells shp_size] in H.
  eapply (ex_intro _ (mkGJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)). unfold go_full. exact H.
Qed.
