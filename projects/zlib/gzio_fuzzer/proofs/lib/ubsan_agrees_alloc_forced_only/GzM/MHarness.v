(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioNodes GzioNodesFO GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MFile MDriver MSafeFO MApiS MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MHarness () := KReplay.lz_vm "##wWI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list!sF45Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!tC?1!s`>t!s`@2!sD=8positive!sKI1!sKG3!ut,5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzM8MHarness5op_okC!w_;3fstI!tElH:GzioDecode3gop!uIo!t&/;dec_op_body!uQ=sndK!zOA1!w8w:le32_rang!zw-!x`91!v=y4le32!{}<3pow!unw7s32_int!tG=opp!ugy3s!uf>6eq_dec!#4&16Specif7sumbool!#4J92eq00C!#4d7not!s?88eq_ind_rK!#5C;1!t:84True00K!sB=1!{5=prod01K!~$}!ziz6v_size!yJ=mul!sC<>pow_pos_nonneg!sN<:pow!sJ&K!xT;1!#:Z;:comparison!#:E=7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v]$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#=o<uni!t\?4kind01!t|F7!sJF4K!uHL!tA77EnvRing5PExpr02!stD3Op2!spG!}O>!v>$!sF=6option!tZ8!ut35!t~I3!sMI5!xa<8B!t@&!sH6!{2-CZ!sT$Checker_sou!y>?!#6c$K!sFA1!t@A=!t@0!sR6!|-&4f!zq5!~H%5False!}0B!~i=!#6e$!#@cy8byte_map!#5c<add!sC<4land!#8O}2!t&zvla01!#<8+!#A_1firstn!#=r<to_na!#?Y=leb!wtj2Gz6GzDe!sd$e!ta=3sub!wM~3!t&~4!#5@D!tM~05!xt;3nth!#3@;3na!#I?l!xS,8SEEK_CUR!ug~6!t&~7!t&~8!t&~9!zBE6!sIE7!#UO=N!#U&-!#Cr=2!u\~:!t&~;!#?1E!}}~0=!t&~A!t&~B!t&~C!t&~D!t&~E!t&~F!t&~G!t&~H!t&~I!t&~J!t&~K!t&~L!t&~M!t&~N!#[e79False_ind!#KJ?3!#c@A2!t'86!#\j$!sB87f_equal!#a1v6land15!tF85proj!#e?w9lor1_byt!#\,=lor!#J[<modulo!#O4x7whences!#g%B2!v8w2z5!ul<=mod_pos_b!#T_5!#^N%or00!|$~<!#sL<!#p=+!tO~0@!t&~?!t&~>!#XB59SatDivModCZ_mod!#co%!s,&".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** The temp file's name, as the file nodes see it. *)
Definition GZP : path := bytes_of GZIO_NAME.

(** What the harness needs of the file system: GzSt's two named premises. *)
Definition gz_fs_ok (FS : Fs.Fs) : Prop := gzio_name_ok FS /\ gzio_name_canon FS.

(* ------------------------------------------------------------------------- *)
(* lps's starting fd table, the temp file's fd 3                             *)
(* ------------------------------------------------------------------------- *)

Lemma h_alloc0 : alloc_fd md_fds0 = wz 3.
Proof. reflexivity. Qed.

Lemma h_lookup0 : fd_lookup md_fds0 (wz 3) = None.
Proof. reflexivity. Qed.

Lemma h_names0 : forall p, fd_names_path md_fds0 p = false.
Proof. intros p. reflexivity. Qed.

Lemma h_hasfile0 : has_file_fd md_fds0 = false.
Proof. reflexivity. Qed.

Lemma h_keyunder0 : forall fs p, fd_names_key_under md_fds0 fs p = false.
Proof.
  intros fs p. unfold fd_names_key_under. induction fs as [|[q d] r IH]; [reflexivity|].
  cbn [existsb fst]. rewrite h_names0, andb_false_r. exact IH.
Qed.

Lemma h_rem_neg : fd_remove md_fds0 (wz (2 ^ 32 - 1)) = md_fds0.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The temp file's name in the file system                                   *)
(* ------------------------------------------------------------------------- *)

Lemma h_dirpre_self : forall p, dir_prefixb p p = false.
Proof.
  induction p as [|a p IH]; [reflexivity|]. cbn [dir_prefixb]. rewrite IH, andb_false_r. reflexivity.
Qed.

Lemma h_strip_self : forall p, path_strip_prefix (p ++ [slash_byte]) p = None.
Proof.
  induction p as [|a p IH]; [reflexivity|]. cbn [app path_strip_prefix].
  rewrite (proj2 (bv_eqb_eq a a) eq_refl). exact IH.
Qed.

(** Setting or removing the key [p] itself shows nothing new under [p]. *)
Lemma h_under_set : forall fs p d, fs_under (fs_set fs p d) p = fs_under fs p.
Proof.
  induction fs as [|[q e] r IH]; intros p d.
  - cbn [fs_set fs_under]. rewrite h_dirpre_self. reflexivity.
  - cbn [fs_set]. destruct (path_ltb p q).
    + cbn [fs_under]. rewrite h_dirpre_self. reflexivity.
    + destruct (path_eqb p q) eqn:E.
      * apply path_eqb_eq in E. subst q. cbn [fs_under]. rewrite h_dirpre_self. reflexivity.
      * cbn [fs_under]. rewrite IH. reflexivity.
Qed.

Lemma h_under_remove : forall fs p, fs_under (fs_remove fs p) p = fs_under fs p.
Proof.
  induction fs as [|[q e] r IH]; intros p; [reflexivity|].
  cbn [fs_remove]. destruct (path_eqb p q) eqn:E.
  - apply path_eqb_eq in E. subst q. cbn [fs_under]. rewrite h_dirpre_self. reflexivity.
  - cbn [fs_under]. rewrite IH. reflexivity.
Qed.

(** A file system where the name is no implied directory keeps both premises. *)
Lemma fsok_of_notunder : forall FS, fs_under FS GZP = false -> gz_fs_ok FS.
Proof.
  intros FS U. unfold gz_fs_ok, gzio_name_ok, gzio_name_canon. fold GZP. rewrite U.
  split; intros H; discriminate H.
Qed.

Lemma h_lookup_set_self : forall fs d, fs_lookup (fs_set fs GZP d) GZP = Some d.
Proof. intros fs d. rewrite GzGhost.fs_lookup_set, path_eqb_refl. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* Decoders, the sealed mkstemp's flags                                      *)
(* ------------------------------------------------------------------------- *)

Lemma h_dec_err : forall ok e, 1 <= e <= 4095 -> dec_rz ok (mkEffect (errno_ret e) [] []) = Some (- e).
Proof. intros ok e He. exact (dec_rz_err ok e He). Qed.

Lemma h_dec_val3 : dec_rz fd_ok (mkEffect (wz 3) [] []) = Some 3.
Proof. exact (dec_rz_val fd_ok 3 ltac:(lia) eq_refl). Qed.

Lemma h_dec_val0 : dec_rz zero_ok (mkEffect (wz 0) [] []) = Some 0.
Proof. exact (dec_rz_val zero_ok 0 ltac:(lia) eq_refl). Qed.

Definition MKF : Z := Z.lor MKSTEMP_FLAGS O_LARGEFILE.

Lemma h_mkf : MKF = 33345.
Proof. reflexivity. Qed.

Lemma h_mkf_node : open_node GZP MKF = NOpenF GZP MKF.
Proof. reflexivity. Qed.

Lemma h_gzp_ok : name_okb GZP = true.
Proof. reflexivity. Qed.

Lemma h_gzn_bytes : Forall (fun c => 0 < c < 256) GZIO_NAME.
Proof. unfold GZIO_NAME. repeat (apply Forall_cons; [lia|]). apply Forall_nil. Qed.

Lemma h_gzn_len : zlen GZIO_NAME < 32.
Proof. reflexivity. Qed.

Lemma h_mkf_okb : forall s, open_okb s GZP MKF = negb (fs_under (gs_fs s) GZP).
Proof. intros s. unfold open_okb. destruct (fs_under (gs_fs s) GZP); reflexivity. Qed.

Lemma h_mkf_guard : forall s, gs_fds s = md_fds0 -> open_guard s GZP MKF = false.
Proof. intros s E. unfold open_guard. rewrite E, h_names0. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The decoder's operands                                                    *)
(* ------------------------------------------------------------------------- *)

(** The most position room, or write input, one operation asks for (gzfread: 255 * 255). *)
Definition KMAX : Z := 65025.

(** The bounds the harness's spec needs of a decoded operation. *)
Definition op_ok (o : gop) : Prop :=
  match o with
  | GPuts v => v_size v <= 16
  | GFwrite sz n v => 1 <= sz <= 16 /\ 1 <= n <= 16 /\ v_size v = sz * n
  | GRead sz | GGets sz => 0 <= sz <= 255
  | GSeek off _ => off <= 256
  | GSetparams l st => in_int l /\ in_int st
  | GPrintfD v => in_int v
  | GPrintfF b => 0 <= b < 2 ^ 32
  | GPrintfC c => 0 <= c < 256
  | GPrintfS v | GPrintfFmt v => v_size v <= 16
  | GFread sz n => 0 <= sz <= 255 /\ 0 <= n <= 255
  | GBuffer sz => sz <= 32256
  | _ => True
  end.

Lemma nth_byte : forall n l, Forall (fun b => 0 <= b < 256) l -> 0 <= nth n l 0 < 256.
Proof.
  intros n l Hl. revert n. induction Hl as [|x l Hx Hl IH]; intros [|n]; cbn [nth]; first [lia | apply IH].
Qed.

(** gzprintf's "%d" and "%f" operands: four input bytes, little-endian, then a C int for "%d". *)
Lemma le32_range : forall d, Forall (fun b => 0 <= b < 256) d -> 0 <= le32 d < 2 ^ 32.
Proof.
  intros d Hd. unfold le32.
  pose proof (nth_byte 0 d Hd). pose proof (nth_byte 1 d Hd). pose proof (nth_byte 2 d Hd). pose proof (nth_byte 3 d Hd).
  lia.
Qed.

Lemma s32_int : forall x, 0 <= x < 2 ^ 32 -> - 2 ^ 31 <= s32 x < 2 ^ 31.
Proof.
  intros x Hx. unfold s32. destruct (Z.ltb_spec x 2147483648); lia.
Qed.

Lemma land15 : forall x, 0 <= x -> 0 <= Z.land x 15 <= 15.
Proof.
  intros x _. assert (E : Z.land x 15 = x mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite E. pose proof (Z.mod_pos_bound x 16 eq_refl). lia.
Qed.

(** gzbuffer's decoded size, a byte with its low bit set, stays a byte. *)
Lemma lor1_byte : forall x, 0 <= x < 256 -> 0 <= Z.lor x 1 < 256.
Proof.
  intros x Hx. assert (H0 : 0 <= Z.lor x 1) by (apply Z.lor_nonneg; lia). split; [exact H0|].
  destruct (Z.eq_dec (Z.lor x 1) 0) as [E|E]; [lia|].
  change 256 with (2 ^ 8). apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
  assert (Hl : Z.log2 x < 8).
  { destruct (Z.eq_dec x 0) as [->|Hne]; [reflexivity|]. apply Z.log2_lt_pow2; [lia| change (2 ^ 8) with 256; lia]. }
  change (Z.log2 1) with 0. lia.
Qed.

Lemma z5 : forall s, 0 <= s < 5 -> s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4.
Proof. intros s H. lia. Qed.

(** One selector's case: compute the decoder on the input's first bytes, then the bounds. *)
Local Ltac dec_close :=
  unfold dec_op_body, byte_or, byte_map, size16_or8, vla_peek, op_ok, in_int, F32_ONE; cbn -[s32 le32];
  try (match goal with
       | |- context [?x mod 5] =>
           let E := fresh "E" in
           destruct (z5 (x mod 5) (Z.mod_pos_bound x 5 eq_refl)) as [E|[E|[E|[E|E]]]]; rewrite E; cbn -[s32 le32]
       end);
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  repeat split; repeat constructor; try assumption; try lia.

(** Each selector [k <= s < 26] in turn, as a literal. *)
Local Ltac zcases H tac :=
  lazymatch type of H with
  | ?k <= ?s < 26 =>
      destruct (Z.eq_dec s k) as [->|Hne];
      [ tac
      | let k' := eval vm_compute in (k + 1) in
        let H' := fresh "Hs" in
        assert (H' : k' <= s < 26) by lia; clear H Hne;
        first [ exfalso; lia | zcases H' tac ] ]
  end.

Lemma dec_op_body_ok : forall sel d, 0 <= sel < 26 -> Forall (fun b => 0 <= b < 256) d ->
  op_ok (fst (dec_op_body sel d)) /\ Forall (fun b => 0 <= b < 256) (snd (dec_op_body sel d)).
Proof.
  ltac2:(KReplay.run1z (kr_t_MHarness ()) [] "#7kgp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2g0000S10g000NS11Q10O1g000nS12g001IS13g001eS14f1O2S15g002CS16f1g002_S17g003=S18g003bS19Q18Q19g004GS1:O1O1S1;O1S1<!s2%=O2S1>O2S1?g004lS1@Q10!s%$2Q13Q14f0O2S1AQ16f0Q17!sw$!s%8!t+&BO1S1CO1S1DO1S1E!s<%F!s,%GO2S1HO2S1Ii201bpB0120S1Jf1O3S1KQ!un$Q!tS&Jf0O3Q!ut$5MS1Lg006gS1Mg007DS1NQ!vD,8`S1Of5!v6%PO3O1!sk+g00:BS1QQ!sW,Q!sI$3O2i212HdpB1121f2!sY0_S1R!sS$O3S1Sg00;?S1TQ!s;&g00<^!sS%O2S1UO2S1V!vR+g00=?S1W!sT'O1S1XO2S1YQ16Q1Xg00>ZS1Z!vn'!vY&[!s6$EO1S1\O2S1]O2S1^O2S1_g00?7S1`Q1X!wW%a!t;%g00@SQ1ZQ!sc&9!s%-!s|&bO1S1cO1S1dO1S1eO2S1fO1S1gg00A0S1hQ1XO1S1iO2S1j!tp$iQ1fO2S1kO2S1lg00BJS1mf6Q14O2g00BjS1ng00CJS1oQ10!s@%3S1pg00CdS1qQ1pO1O2Q1nQ!sH%7!sH&rQ1qQ1rO1!u7$LQ1M!w_0Of8!vT+2S1s!x90Q!x42s!x4%f0!t2&8!t2&tg00D=S1u!s]$4!{5'!{''!{[$vO2S1w!tS;1!tS/x!tS@x!tS%S1yi222Hs!yd$2i233sel!{G$3!y/+!v^$S1z!w'$4!tX$O2S1{g00D[S1|g00E6S1}Q!z0$ERS1~Q1UO4S2!u8%Np-0!t{1g00EnS21!s91FNS22!y#-!}X%;O1S23O1S24O1!y3$25O!u`,4S26O3Q1}!yn%GjS27f!uY$7Q!~'$28O2S29!tX$!uG%7!y|$f2O2S2:Q13f2Q28O2O2!sJ51O2S2;Q13f1!sJ+oQ10Q!t3%g00IGS2<f2f1O2O3!v7$2=!w~'3!#4'%!{C+dO1S2>O1S2?!u@%@!sX%!sR$1Q1GO2S2B!uC$!s%$2A!ta-g!t\%CQ16f1!{Q%2DO!sE-0O2S2E!yE&!sE$FO2S2!s{$H!su$G!yh0]O2S2IO2S2JQ1IQ29Q29!tJ,!vp$!#6<A8Q2>!w[%!s$1S2KO2S2L!sn'!ts%5!vf&@O2S2MO2Q2AO2S2N!tB1}Q1}i241oi251ci261vi272szi281ni293offi2:6whencei2;1li2<2sti2=5flushi2>3errn01124000N101251012630127128126101272012912:0000!sL+72112;12<1012=!s^$1012!sG,!s5$60!s#&!sY$00002!t'&!s?'!sA%>!};;26!};%e!~-:!|{$!~/+2O!~/?!sD$3O2e!}r$2f9f0f7O7i2?1!s9%?!{{%qQ1t!zv%dS2PQ1[Q1\O2S2Q!~;'[O2S2R!~W'\O2!s?']O2pB1000S2S!s/'T!sN'!s\$UQ1}g00JLS2V!t$%f1O3pB0000i2@2Ha!tX$@S2WQ!sS$!sd'!t%+pB1!sF$XQ!tj&eO2S2YQ!t_,e!t_,f!t_,Z!s/'[!t#&!tO&e!tO,!tI'\!tI1f!tI3]f1g00K0S2^g00KJS2_g00L0S2`!u`'O2Q2ReS2aO1S2bQ2Zf4Q!s3%cQ2S!we$Rg00LQS2dO1Q11Q2d!w:$M=Q10!}|%eg00M[S2f!#5S&N9S2gg00N]S2h!s;'OHS2ig00OgS2jQ2jg00PGS2kg00PgS2lQ!sQ&Q2iQ!sG$Q!sB$QKS2m!sB;oS2nQ10g00RZS2o!t}$:O2S2pg00S=S2qg00SdS2r!#9~$O2S2sO4g00TGS2tO7O6g00TgS2uQ2jO1Q2g!t9:UIS2v!sB7Q!tl9Q!tg$Q2sg00UmS2wQ2pO4Q2tO7S2x!s[Bpg00VTS2yQ!u/&=O2S2z!sf+{O7Q!u$+!tdW!s|%!#8f$O2S2|Q!to/Q2{O7S2}O8O8g00W;!sq,kO2S2~g00W]f0f2Q!yo$XOS30g00XoS31!#9L$!s6$YOf0f2O2Q31O3dg00Z;!wM%f1O3O4S32i2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!{f$DS33!su$oQ10f!xL$3g00ZZS34!{m%Q1?Q12Q2:Q16f2!vd%35!|3-!|9'DS36f0f@f7f>O3i2E7__arith!tE$Ei2F6__sat4!s6$Fi2G!s6%2!s6$Gi2H!s6%1!s6$H!s<'I!s<%3!s6$I!sb%!#=&19!~a$f9!#?o%Q1mf:!w_,!#CB+!s;,3S37Q1qQ37!sH1;!sH/8!sH$8!#Ci<<!#73,39!#73>!sD$!#Ci-<!t7/:Q!#Ci%!s9%Q10!uW20O2Q1vO2S3;Q1yi2J3Hs!w;%J!#Bx0!sg'!ur,6!s;,!#C+$3<Q1|!sS'CO1S3=Q28O2S3>Q1SQ2QQ2TQ2WQ2XQ2YQ2[Q2\Q2]Q2bQ2ZQ!#4~%RQ!#4v1[7S3?!{D&!#4o$!|JG3!yb$@!|E$!s7$!tV%A!|P+~Q3!y4%A!{0%!{#%Q3>f0!yk%S3!s:%F!yD%!yP/!yF/S3CQ1UO4!vE$!#ES7[US3D!w?$!wx'D!sG-O2S3Eg00\5S3F!#6%$]TS3Gg00^1S3H!#AK%cO1S3IO2!wF,!#P#%3JQ3=!yC+3S3KQ!#Fi2^Og00_kS3Lf1g00aGS3M!t8%afS3NQ30!s4%bFS3O!sI$bcS3P!}l$O2S3QO2g00d9S3Rf!xo/3Qn01!#?a$20000!yd$3O2S3S!s1$4S3Ti2K1xi2L2d1n200112K0001!#@K%LS3U!#Gv$29Q2=Q2AQ!#Eh1!#Dz'!#De:!#C~'!#Ca6!#Bs~!#Bsf3U!#BsB!|o'!~k,V!~k@V!#Bx-Jf=f0f3O7!#Bs03:O1!}CI0!}F3Q2e!}<,!#<y7Q!#>g8!#<?BQ2qQ2|!}T&O6Q!#>-@Q2}!#<Nf[O2S3W!#<I53XO8O8!#3':!#:|&Y!#:|/!#6r&Q!#:|+2Q2;Q1>!#MM+[!#<\$!#;%9Zf0fDf7f:O!#:0$E!#4-F!t%,=!#:I$=!#:I,>!uZ$!#9z+!s6$3S3[!xu$[!#:?0?!sC&\!sC$\!#::<@!zM/]!zM@]!#::1@!t2&^!#:5&[!#:0,[!#:',_Q1y!#U}$!#9|0[!uH&6!s1$!#9m%`Q1|!#O^&!#:H+!#8Q$aQ3>O2S3bQ12Q3b!#SX&<Q3=!sH&cQ3cO3S3dO2S3eO2Q1SQ1|Q3bQ3e!s/$aQ3>!#:[VQ!#:VP|Q2wQ3@!#:@Ca!#:@+f!y8H3CO4S3g!uK'dQ3gQ2^Q10Q3cO2O4O4!#:`>Q!#:[1EQ3K!s:6FQ3JQ3=f0O3!#9w3dVf3f1Q3LQ2<f3f!yN$hQ3M!tQ$!#9v%Q3OQ3hQ3QO2Q3RQ3h!#9_EO3f0O4i2M6nitemsi2N2d2!#9^2M12NS3i!s=01!#9u&j!#9u~!#9u~!#9ugj!#9uB[!~I/k!~I@k!#Uj0A!#9p7^!#9p~!#9p\3W!#9pK3X!#O@i!#hM'3lO2S3m!#9}6n!#9}F!#S\$!#9}&[!#9x1!#6W$1O2!#:#-3l!#:#?pf0fH!#:#Y3lfA!#:#$A!#:#,BQ3l!#9b-!s6$3S3q!y+$q!#:#0C!sC&r!sC$!#i~=D!z\/!#i~?3!#i~2D!t2&t!#:#%3lQ!#:#'3l!#:#,u!#:#&!#L}03l!uH&6!sa$!#:#%v!#:#&3Q14!#9U%w!sU$=!#bh$3xO2S3y!#9Y&wQ3x!#9P~!#9P%s!#9PIw!#9P+z!xaH!u1~!u1%!#O$/!v_${!u<Dx!u<,|!u<GO4S3}!#mZ$3~!#;K:!#:q2f2S40Q3=O!#m3-41!#9D~!#9D~!#9Df41!#9DA3l!}f-42!}f?!sD$!#L6,E!#9D7tO!#9D~!#9D\m!#9DLn!#9DiBO1S43O2S44!#9?545!#9?E46!#9?-3l!#9?43l!#9?243!#9?>47f0fL!#9?Y43fE!#9?$E!#9?,FQ43!#8z-!s6$3S48Q1qQ48!#9?0G!sC&9!sC$9!#9?<H!zW/:!zW@:!#9?1H!t2&;!#9?%43!#9?+43!#9?+4<!#L@843!uH&6!sa$!#9?$4=Q3OQ3=Q3P!z{&!tk'>O2S4?Q30Q3!w\+0!wx&GQ14!#G\+S4@!s3'!#Gd0Q1GO2Q1SO2S4Af0!#`A%4@!#x`$4B!#`9Y!#8#Og00gNS4C!#:=&|O3!#87+!tV%D!#87B4B!#87'4!yoJUO4!#c$,:O!#{L%4F!uj~!uj+!#OH%!uOFF!uO,G!uOLn011200102010!#i_$0!#:lJh1S4H!#NF%4?Q3Gg00iMS4I!wq%iiS4J!zD'Q14O4S4K!#g0-!y}7S4Lg00jHO2!#;h-M!#;h~!#;h~!#;hgM!#;hA43!~J/N!#47?N!#N-0I!#;h64;O!#;h~!#;h[44!#;hK45!#N-l!$8V'4OO1S4PO2S4Q!#;u6R!#;uFS!#;u-43!#;u443!#;u3P!#;u?Tf0fP!#;uZPfI!#;u$I!#;u,JQ4P!#;X-!s6$3S4U!y4$U!#;u0K!sC&V!sC$V!#;u<L!zd/W!zd@W!#;u1L!t2&X!#;u&P!#;u,P!#;u,Y!#N684P!uH&6!sa$!#;u%ZQ!#5BLkbS4[!#4A-\!#4A~!#4A~!#4Ag\!#4ABP!x[/!#fl?4]!#I'0M!#4A7X!#4A~!#4A]Q!#4ALR!#4Ai;O1S4^O2S4_!#446`!#44Fa!#44/P!#445P!#443^!#44?bf0fT!#44Z^fM!#44$M!#44,NQ4^!#3o-!s6$3S4c!y#$c!#440O!sC&d!sC$d!#44<!zW0e!zW@e!#441P!t2&f!#44&^!#44,^!#44,g!#I'9^!uH&6!sa$!#44%h!#44Mm>S4i!#44-!#hW~!#hW~!#hWg4!#hWB4^!x[/!#hW?4!#hW1Q!#447f!#44~!#44]_!#44L`!#44ibO1S4lO2S4!#hR64!#hRF4o!#44/^!#445^!#443!#hR?4pf0fX!#44ZlfQ!#44$Q!$8c$4q!#47$RQ4!#hU/!s6$3S4r!y&$r!#470S!sC&s!sC$s!#47<T!zZ/t!zZ@t!#471T!t2&u!#47&!#hU,4!#hU,4v!#AE9l!uH&6!sa$!#47%w!#47MnZS4xQ!$Q\14y!#4<~!#4<~!#4<gy!#4<B!#cO/z!x`@z!#AJ0U!#4<7u!#4<~!#4<]!#cOL4!#cO`!#lV%!#4%1{!#4%F|!#4%/!#c<54!#c<33=!#4%?}f0f\!#4%$S4~!#4+S3=fU!#4+$U!#4+$5!}}$mfVQ3=!#3g-!s6$3S5!xr$51!#4+0W!sC&2!sC$2!#4+<X!zJ-53!zJ?!sD$!#4+-X!t2&4!#u[&=!#4++3=!#4++55!#A=8!$/i%Q16!sa$!#4+$56Q!#pUK106S57!#pU258!#4+~!#4+~!#4+f58!#pUB=!x`/!$IR?59!#AB0Y!#4+654!#4+~!#4+\!#zO'!#4+E{!#[klBO1S5:O1S5;O2S5<!#4G55=!#4GE5>!#4G-3=!#p]5=!#4G25;!#4G>5?f0f`!#4G%5@!#4GS5;fY!#4G$Y!#4G%A!#4G$ZQ5;!#4&-!s6$3S5B!y5$B!#4G0[!sC&C!sC$C!#4G<\!ze/D!ze@D!#4G1\!t2&E!#4G%5;!#4G+5;!#4G,F!#AM85;!uH&6!sa$!#4G%G!$=}0g!#p:,5H!$QE/fO2S5IO2S5J!sT-[O2S5K!$>z&!sJ$LO2S5MO!$>2&5JQ5M!s/$HQ5I!#pT~!#pT%1!w%$g0125S5NQ10Q3Wg012XS5OQ1dO1O3S5PO2S5!#cn$|!#n:B5H!#n:'5R!yrH2^Q2_g0136O2S5S!#pp$5KQ5L!#p`~!#p`$!uL%!$6|'!uL=K!uL,T!uLH5S!$@fC!#:j23\S5U!yZ,[O!#o_-5V!#:r~!#:r~!#:rgV!#:rA5;!#33-!#gy?5W!#Gx0]!#:r7EO!#:r~!#:r[5<!#:rK5=!#:ri8Q4OO1S5XO1S5YO2S5Z!#:r6[!#:rF\!#:r-5;!#:r45;!#:r3Y!#:r?]f0fd!#:r&^!}[%!}XH!t++]!#:r$]!#:r%_!#:r$^Q5Y!#:U-!s6$3S5`!y5$`!#:r0_!sC&a!sC$a!#:r<`!ze/b!ze@b!#:r1`!t2&c!#:r&Y!#:r,Y!#:r,d!#H;85Y!uH&6!sa$!#:r%e!#UAL158S5fQ14O!#H;/g!#4G~!#4G~!#4Ggg!#4GBY!x`/h!x`@h!#H;0a!#4G7c!#4G~!#4G]Z!#4GL[!#H;k!#4G$iO1S5jO2S5k!#4G6l!#4GFm!#4G/Y!#4G5Y!#4G3j!#4G?nf0fh!#4G&o!#4GTjfa!#4G$a!#4G%p!#4G$bQ5j!#4&-!s6$3S5q!y5$!$L91c!sC&r!sC$!$L9=d!ze/!$L9?5!$L92d!t2&!$L9&5j!#4G,j!#4G,!$L995j!uH&6!sa$!#4G%vQ3OQ43Q4>O2S5w!$9h,!#Gv$4!$9n'1X!#:E%!s%e!%3p$!s$OS5x!$3}15y!uB&yQ1]!#tp$SO2S5z!$;1%_!#Ib%1YQ1^!~%Gp-0!~+Z!|l:xg016T!sB7f3O6S5!|D$|!}[,x!|MCi2O4__p!$|e$OS5}!u%'2Q1Af!yi$~Q15!|-/!s+$OS6!x/$^Q1Xfi!#koO!#JG$!$<>&!y%'5xO2S61!wE$x!%7Z$62O2S63!w;&61Q62!$RP~!$RP-!#4X$5xO2!#J~B61!#J~'64!uvQ!$<e]178S65!$<e%5wQ1XQ!{43!#>%/66!#>%~!#>%~!#>%f6!%9w%S67!#>+<j!#6E,68!#6E>68!#KM0e!#>+7!$Pp~!$Pp]5k!#>+Ll!#>+h23O1S69O2S6:!#=|56;!#=|E6<!#=|/j!#=|5j!#=|269!#=|>6=f0fl!#=|%6>!}z%!}wH!t++!%=;$fe!#=|$6?!#=|$fQ69!#=_-!s6$3S6@Q1qQ6@!#=|0g!sC&A!sC$A!#=|<h!z]/B!z]@B!#=|1h!t2&C!#=|%69!#=|+69!#=|+6D!#KE869!uH&6!sa$!#=|$6E!#KEM8TS6F!#4=-G!#4=~!#4=~!#4=gG!#K@A69!x[/H!x[@H!#K@0i!#4:66C!#4:~!#4:\6:!#4:K6;!#K@i<O1S6IO2S6J!#4:6K!#4:FL!#4:-69!#4:469!#4:3I!#4:?Mf0fp!#4:&N!#4:TIfi!#4:$i!#4:%O!#4:$jQ6I!#3u-!s6$3S6P!y,$P!#4:0k!sC&Q!sC$Q!#4:<!$%:-6R!z]@R!#4:1l!t2&S!#4:&I!#4:,I!#4:,T!#K886I!uH&6!sa$!#4:%U!#4:M:0S6V!#4:-W!#4:~!#4:~!#4:gW!#4:BI!x[/X!x[@X!#AN0m!#4:7S!#4:~!#4:]J!#4:LK!#euk1bO1O1S6YO2S6!#er66!#erF6!#er/6I!#4?5I!#4?3!#er?6]f0ft!#4?&!#erT6Yfm!#4?$m!#4?%!#er%nQ6!#er/!s6$3S6`!y2$!#er1o!sC&a!sC$!#er=p!zb/!#er?6!#er2p!t2&!#er&6!#er,6!#er,6!#er96Y!uH&6!sa$!#4?%!#erN;LS6f!#4?-!#em~!#em~!#emg6!#emB6!#em-6!#em?6!#em1q!#4?7!#em~!#em]6!#emL6!#emf3IO2S6i!#426j!#42Fk!#42/!#e]56!#e]33!#AK@lf0fx!#42&m!#42S3Ifq!#42$q!#42%n!#42$r!ub$!#3m+!s6$3S6o!x}$o!#420s!sC&p!sC$p!#42<t!zU/q!zU@q!#421t!t2&r!$<;&!#AK,3!#AK-s!%2p9I!uH&6!sa$!#42%t!#42M<hS6u!#42-v!#42~!#42~!#42gv!#42A3!#AK/w!x[@w!#AK0u!#427r!#42~!#42]i!#42Lj!#42_3A!#4#6x!#4#Fy!#4#-3!#A353!#A3328!#4#?zf0f|!#4#&{!#4#S28fu!#4#$u!#4#%|!#4#$vQ28!#3b-!s6$3S6}!xr$}!#4#0w!sC&~!sC$~!#4#<x!zJ-70!zJ?!sD$!#4#-x!t2%71!#4#%28!#4#+28!#4#+72!#A3828!uH&6!sa$!#4#$73!%%_,FO1S74Q2KO2S75!%%b~!%%b+rQ10Q74O2!#l8+!tN%6!#l;B75!#l;&!x]I!$81M>DS77Q7!$&`07!$Ku~!$Ku~!$Kug7!$KuB2!&34-7!$Ku?7!$Ku1y!#6e671!#6e~!#6e\!%m2'!#6eEx!$&`k1CO1O1S7:O2S7;!#6}57<!#6}E7=!#6}-28!#6}428!#6}27:!#6}>7>f0p+01A!#7$%7?!}IO!t/'!#}a$fy!#7$$7@!#7$$zQ7:!#6c-!s6$3S7A!y5$A!#7$0{!sC&B!sC$B!#7$<|!ze/C!ze@C!#7$1|!t2&D!#7$%7:!#7$+7:!#7$,E!#D%87:!uH&6!sa$!#7$%F!#D%M?`S7G!#4B-H!#4B~!#4B~!#4BgH!#4BA7:!x[/I!x[@I!#D%0}!#4B7D!#4B~!#4B\7;!#4BK7<!#^Nk5!%5{$7JO2S7K!#4B6L!#4BFM!#4B-7:!#4B47:!#4B3J!#4B?N!#4B$E!#4B&O!#4BTJf}!#4B$}!#4B%P!#4B$~Q7J!#3}-!s6$3S7Q!y5$Q!#4B/p+01@!sF&R!sF$R!#4E;p+01A!zk/S!zk@S!#4H0!sd%!t8%T!#4K&J!#4K,J!#4K,U!#DM87J!uQ&6!sa$!#4K%V!#4KMA<S7W!#4K-X!#4K~!#4K~!#4KgX!#4KBJ!x^/Y!x^@Y!#Ag/p+01B!#4N7T!#4N~!#4N]K!#4NLL!#Ajk!#4N&ZO2S7[!#4N6\!#4NF]!#4N/J!#4N5J!#4N3Z!#4N?^!#4N$I!#4N&_!#4NTZ!xr$!}e$!s0$!#4T%`O2Q1mp+01CQ7Z!#4:1!s9$3S7a!yA$a!#4Z3D!sF&b!sF$b!#4Z?E!zz/c!zz@c!#4Z4E!t8&d!#4Z&Z!#4Z,Z!#4Z,e!#B#9Z!uT&6!sa$!#4Z%f!$?J%3yQ3yO!%}6'y!s%$}Q3}!$`wQBXS7g!$uS+!#5-+h!#5-~!#5-~!#5-gh!#5-BZ!y2/i!y2@i!#BS/p+01F!#5-7d!#5-~!#5-][!#5-L\!#BVlX!#5-$jO2S7!$SQ67!$SQF7!$SQ/7Z!#5-5Z!#5-3!$SQ?7n!#5-$M!#5-&!$STT7j!xr$!#5-'F!#5-%p!#5-'GQ7j!#4f1!s9$3S7q!yA$q!#5-3H!sF&r!sF$r!#5-?!#gR-7!$Sf?7s!#5-4I!t8&!$Si&7!$Si,7!$Si,7u!#Bb9j!uT&6!sa$!#5-%v!#BbMD4S7w!#4Z-x!#4Z~!#4Z~!#4Zgx!#4ZB!$J#-7y!x^@y!#Bb3J!#4Z7!$J&~!$J&]7!$J&L7l!#Bbl!#4Z%zO2S7{!#4Z6|!#4ZF}!#4Z/!$J/57!$J/37z!#4Z?~!#4Z$Q!#4Z%80!#4ZTz!xr$!#4Z'!#MK$S81!#4Z'KQ7z!#4:1!s9$3S82Q1qQ82!#4Z3L!sF&3!sF$3!#4Z?M!zz-84!zz?!sD$!#4Z1M!t8&5!#4Z&z!#4Z,z!#4Z+86!#Bb9z!uT&6!sa$!#4Z$87!#4ZMEPS8!#g[+4S89!#4Z~!#4Z~!#4Zf89!#4ZBz!x^/!%yt?8:!#B63N!#4Z685!#4Z~!#4Z]{!#4ZL|!#B6liO1O1S8;O2S8!%7v68!%7vF8!%7v/7z!#4Z5z!#4Z28!%7v?8?!#4Z$U!#4Z&!%7yT8;!xr$!#4Z'N!#4Z%A!#4Z'OQ8;!#4:1!s9$3S8B!yA$B!#4Z3P!sF&C!sF$C!#4Z?Q!zz/!%83?8D!#4Z4Q!t8&!%86&8!%86,8!%86,8F!#B688;!uT&6!sa$!#4Z%G!#4ZMFlS8H!#4Z-I!#4Z~!#4Z~!#4ZgI!#4ZA8!%1^-8J!x^@J!#B63R!#4Z7!%1a~!%1a]8!%1aL8=!#B6l!#4Z%KO2S8L!#4Z6M!#4ZFN!#4Z-8!%1^58!%1^38K!#4Z?O!#4Z$Y!#4Z&P!#4ZTK!xr$!#4Z'R!#4Z%Q!#4Z'SQ8K!#4:1!s9$3S8R!yA$R!#4Z3T!sF&S!sF$S!#4Z?U!zz/T!zz@T!#4Z4U!t8&U!#4Z&K!#4Z,K!#4Z,V!#B688K!uT&6!sa$!#4Z%W!#4ZMHHS8X!#4Z-Y!#4Z~!#4Z~!#4ZgY!#4ZBK!x^/Z!x^@Z!#B63V!#4Z7U!#4Z~!#4Z]L!#4ZLM!#4Zh24O1S8[O2S8\!#4U6]!#4UF^!#4U/K!#4U5K!#4U3!&iz?8_!#4U$]!#4U&`!#4UT[!xm$!#4U'V!#4U%a!#4U'WQ8[!#451!s9$3S8b!y<$b!#4U3X!sF&c!sF$c!#4U?!$Ry-8d!zu@d!#4U4Y!t8&e!#4U&!&j@,8!&j@,8f!#B19[!uT&6!sa$!#4U%g!#4UMIdS8h!#4U-i!#4U~!#4U~!#4Ugi!#4UB!&dR-8j!x^@j!#B13Z!#4U7e!#4U~!#4U]\!#4UL]!#B1k23!#B1$kO2S8l!#4Z6m!#4ZFn!#4Z/!&dU58!&dU38k!#4Z?o!#4Z$a!#4Z&p!#4ZTk!xr$!#4Z'!#v2$S8q!#4Z'[Q8k!#4:1!s9$3S8r!yA$r!#4Z3\!sF&s!sF$s!#4Z?]!zz/!%{A?8t!#4Z4]!t8&!%{D&8k!#4Z,k!#4Z,!%{D98k!uT&6!sa$!#4Z%!%{DM1K@S8x!%M%28!%{D~!%{D~!%{Dg8!%{DB8k!xc/!%{D?8z!#B63^!#4_7!%{G~!%{G]8l!#4_Lm!#4_`z!#4G4!#4DF{!#4D/k!#4D5k!#4D21!%{D?8|!#4D$e!#4D&}!#4DS1=!xW$!#4D'!&;$$S8~O2g01L\S90!#3Y=_!yt-91!yt?9!&gW%!yPG!%FP&!yS1g01M;S92Q10!$WE&f1Q2eO4S93!ymD!xU]o!tZ$!&wh%2S9!&R,&!scA94Q2yQ!'I]'O!'IZ+5{!y@C!s+$O!u|'!xv'!#6`&f2!xr/!s+$OS95f0Q34p+01ff7!%ITNO!tU%2i2P3Hn!~[%Pf0O1i2Q1s!'&#%Q00021112?11128!sX$Q!s+$J!sW,!sRD2!sRN!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~%i2R1!#4K$Ri2S4Hle!#~J$S!#9s9f!'b_-96!#9p?6!#@f-1!sJ$!sn'!s4%!s^&g01MYS97Q10f2f0O3O3!tL;9Q!sM%3f1O3O2S9!%Q5?9!$eM%pB1121f!t@,!sl&!#FN+!tA$!sk+o!sh'f1!sP&!ul,3S99!tn=;!sV&5!t$-2S9!#zN?9!#zN%S9;!#9W$!#It%!s|'!so%!t#&2!tW/<O3!sP=3!sP/=O3g01N9S9>!sU4!w[0p-!tM$}Q34n10112;0002!s%$!s#$!x:$?S9?Q1~Q99f0O6Q34Q90Q9;f0O2i2T2H!yY%T!sR$Rf0O!%^r$R!xp0!'ll$6!'oJ&9@O2S9AQ1K!uH/!x['2O3S9B!s5&:!w|1!sT34f3O3S9C!s5&;!sT/g01NUS9D!uj1!s-3!xl+0f5f0i2U1z!v&212U12;!v&'E!xc'f4O3S9F!s5&!'[d+3!vE$!ym-!ye-Q!t\/!|040f0f7f1!tM@G!t>&6f5O3S9H!s5&!'Vn,f1!tM&0f6f=!vS&0!'`6$!$ev'8f?O3!#Pr$f!zg%!t~,9!yb/IQ9A!{2+f;O3S9J!{v;!|x'D!{v1K!{v@K!{v'Li2V3Hr1!}v$Vi2W3Hx!s3%W!#Bi&012U!tx/8!w;/Q9I!uG$!t^'!{W3!#Ch$4fCO2Q16fC!zI$O2!zC$!uF9K!uF&E!uF1M!uF@M!#44,V!u5'012;!tP,!$QC$fB!tP+Sg01O2S9NfDg01PMS9O!sQ&D!sQ%D!sQ$!#5]$!sn+Q3HfD!%4N$9PO!s;$9P!s6$O2g01PhS9QfEf2!sY-g01RFS9RfEQ1!&7P'9S!#V/$9S!t_+VQ1_Q1aQ1l!&bK$14O!$`X,!s6$3S9TQ1qQ9T!#X}/fO!sC&U!sC$UO!$mt;P!v|&J!v|1!'YC?9V!#Y%0fP!t<&W!#X~%!+%n%!+%Y=!tC%M!tC1!%I6?9X!xA-!#gA'{!#YJJQ22fLO!#YD-9!#tT~!#tT~!#tTg9!#tTB14!wk&L!wk1!#t^?9!#t^/!&c&$O!#YK29WO!#YKH33Q36!&^m%V!#ON&i2X!'n\$5!s6$X!s+$!#OF$!#OR/!sD%!}&'!|u%fQO2Q!&^r+!}3+!|F,!s;,3S9[!t|$!'[T1S!sH/\!sH$!'[Y=T!vc&N!vc1!&su?9!'[c2T!tA/!'[h'!&<~&0Q3;!|wCQ!tM1_!tM@_!|w-!#c^&!'o$'3GQ3Hf!#57$!v_-!%0w$S!#X@\!%ym\5{!#^pDw!%8{,!'yx,!s]?!'7&%pQ2|O3S9`Q2w!%&%,!#W|GS9a!#X#'f1!+1?$!#8g$!vh%!'mK-S9b!vc$!#X>6cf0!#9b+W!#9b%dO2S9eQ9dfB!#XQ/!{wD!']hO!']T%!y]&P!#?z-fO3Q3T!#LW%!'n{09!%P3~!%P3~!%P3g9!%P3B!}q'9fO2S9!%P3?9!%P3/!&e=99!'\+J3YQ3ZQ!&a1/!#6>I[fUO2Q!&a#+!'j]0!s6$3S9i!t\$i!#6/0W!sC&j!sC$j!#6&<X!y|&R!#4[0!&uk?9k!#6&1X!t<&l!#5}&[Q10Q3_!#5xBU!tC1m!tC@m!#?q5!'k3:GQ3HfT!#6-1S9nO2S9oQ13Q9n!'|r$9pO2S9qQ!'kU19n!'X~$9rQ9rO3S9sO2S9tO!$mE&9qQ9t!s/$oQ9p!#7#~Q!&12-!#6p?|Q2wQ9`!#6'Qu!tg&5~!v_/9b!#5k8v!#5k$3Hf[!#5h%w!w'%9wfF!#5hO!|HG9aQ!#7,,9w!t6V!&2q$3bQ9sQ!'pLO!'o4%!u=g!+'A%!txE!'om$9r!'omW!#9'0T!#9'-xO3Q!'n199!#z|~!#z|~!#z|g9!#z|B1[Q9xO2S9!#zw?9!#zw/!&j799l!#8~JoQ3pQ!&eh/!#8~H3lfYO2Q!&e^+!'i\0!s6$3S9{!t\${!#8~0[!sC&|!sC$|!#8~<\!yw&V!#7a0}!v>@}!#8~1\!t<&~!%]t&l!s+$u!#8~BY!tC0:!%R8?:0!#Gx6!'j2/fXO2S:1Q13fX!'fO$:2!#81':1Q:!&>[H5}Q!&@H$6f_!#WS$_fL!#5cr!#I7~!#I7:y!'Uu+S:3O7S:4!#:&IpQ2wQ!'j<'!#:&I:5!#I//HO2S:6Q2M!#:#5:7!#8e&f_!w6U!%'hNQ40fXO!#Wi-:!%TP~!%TP~!%TPg:!&yGCl!}c&X!}c1!%TZ?:!%TZ/!&e]99~!#6@I46Q47Q!&a6/!#6@H43f]O2Q!&a++!'f]0!s6$3S::Q1qQ:!#Wk1_!sC&;!sC$;!#6@<`!v>&Z!v>1<!v>@<!#6@1`!t<&=!#6@%!'fg$4<!#6@B]!tC1>!tC@>!#H@54=Q!'fp'!'f/&!'e|L4!#S5N|Q!'d9L!'by%!t#G!|p$0!&M:UQ4HQ4LQ4IQ10Q3Ng01RcS:?f\Q4PO2O1g01SCS:@Q14O4O!%7r-:A!#39~!#39~!#39gA!#39A43!z\&\!z\1!&Ej?:B!#BS0!&dO7:=!#39JSQ4TQ!&`$/!#39IPfaO2Q!&_v+!']y0!s6$3S:C!t\$C!#390c!sC&D!sC$D!#39<d!v>&^!v>1E!v>@E!#391d!t<&F!#39&P!s+$Y!#39Ba!tC1G!tC@G!#BS54ZQ1|!zi$!s['!t#%!&oe+3S:HO3Q1~g01TaS:!%{3$J!sH,!%mU&4f`O2Q16f`!'s>$!#B}Qg!#B}$gfT!#B}~!#B}O!#B1,:3!#A_JJ!t=&:6Q9@!#AU6K!#AU'g!ufU!#AU$6!#AWK[Q:HO4S:L!#5;~!#5;~!#5;gL!#5;BPQ:HO2S:!#|2?:M!#A?0!&[O7:F!#5+JaQ4bQ!&W0/!#5+I^feO2Q!&V~+!'^q0!s6$3S:N!t\$N!#5+0g!sC&O!sC$O!#5+<h!~f&b!#3g0P!v>@P!#5+1h!t<&Q!#5+&^!s+$g!#5+Be!tC1!&K9?:R!#A?6h!#5+8d!#5+-SO3Q1~Q!#5#'d!#5#4d!#5#$d!#5#Wk!#5#$kfX!#_cs:JQ!#3M,k!t4U!#3MRiQ:SO4S:T!#3M~!#3M~!#3MgT!#3MB^Q:SO2S:U!zp@U!#AS0!&Zb7:Q!#3MJoQ4pQ!&VC/!#3MIlfiO2Q!&V9+!'^/0!s6$3S:V!t\$V!#3M0k!sC&W!sC$W!#3M<!#P~&f!~01!$-V?:X!#3M1l!t<&Y!#3M&l!s+$v!#3MBi!tC1!$'-?:Z!#AS6!$b?KQ4xfhO!#W0/[!|9~!|9~!|9j[!|9C!y0'h!wk1\!wk@\!#<o0!&Vp7:Y!|HK|Q4}Q6!#W0T3=fmO2Q!&RB+!'ZK0!s6$3S:]!t\$]!|H1o!sC&^!sC$^!|H=p!v>&j!v>1!$-#?:_!|H2p!t<&`!#fJ&=Q10Q55!|HCm!tC1a!tC@a!#<o556!#fJ/lO2S:bQ13fl!#fJ%cO!#fJ'bQ:c!#<JRs!#<J$sf`!#<Jt5Q!#cH,s!t4U!#cHO57fl!#3>0d!#3>~!#3>~!#3>gd!#3>A!#vC'l!za1!'}l?:e!#<`0!&Uo7:`!#3>I5>Q5?Q!&QX/!#3>H5;fqO2Q!&QN+!'YB0!s6$3S:f!t\$f!#3>0s!sC&g!sC$g!#3><t!v>&n!v>1!$/z?:h!#3>1t!t<&i!#3>%!'YL$5F!#3>Bq!tC1!%$q?:j!#<`5!'Yp3fpO2S:kQ16fp!'Y@$:lO2S:mQ!'YC,!s4$!s/$kQ:l!#Ui~!$'xK5!+>+0S:n!#V>Jo!$'{+2C!#V>6p!#5Y$w!#5Y$wfd!#X~~!#X~Z!#tnE5P!v;+q!v;Kr!#YS+!v/$!v;4s!#7`'w!v;UO!']$Q!'[h%!w9C!'[hRQ5Ufp!'[]2:t!#8f~!#8f~!#8fgt!#8fA5!$c;&p!#410u!#41?u!#D~0!&ZK7:i!#8fJ\Q5]Q!&V?/!#8fIYfuO2Q!&V5+!'W60!s6$3S:v!t\$v!#8f0w!sC&w!sC$w!#8f<x!v>&r!v>1!,X]?:x!#8f1x!t<&y!#8f&Y!s+$d!#8fBu!tC1!$1#?:z!#D~6!&ppKQ5fftO!#B0/{!|H~!|H~!|Hj{!|HCY!wk&t!wk1|!wk@|!#B00!&T-7:y!|HKmQ5nQ!&O_/!|HJjfyO2Q!&OU+!'S70!s6$3S:}!t\$!&_W1{!sC&~!sC$!&_W=|!v>&v!v>0;!$4O?;!&_a2|!t<%;!&_a&!'SA$5!$5lCy!tC1!+o1?;2!#B06vg01UBS;3Q:?fxQ4PO2S;4g01VYS;5!s8$!'qP$Q!,Ty$4PO2O2S;6O3O2g01W@S;7!u<%Q;4Q14O3Q!s70!$Y@&!s<1[!s723l!$ky&Q;4Q4!tw$!s$%!sM,:?fy!to&8!t738!t788!t738!t708!t7-!#3D:10Q3EQ:?fz!tI&9!%>:3WZS;:!'MT,i!tZ'!'MY=;;g01Y6S;<Q3Ef0Q!s-'!t&3Y[S;=Q3LQ3=!,3n24?Q3RQ3=!$[\,4>!tA<!y6$>!tR1?Q;?!t@4[7S;@Q!sQ3Ai2Y2p0i2Z2p1n0112Y00031112Z!s'$01!u:+!s~9\SS;B!,5y+!$K5&4>O2S;C!+mH,!vT?D!tI80Q66i2[1p!sD$[!sD'Y!s'$01S;EQ;?i2\2nf!sH$\0003001112[!s'$S;F!#8S~!#8S~!#8Sf;F!#4=0Q;9!|n%!$mt/!|->f0Q;;Q!w,$!w#;!'Hr~!'Hr~!'Hrg;!$&:'012US;HQ!'cO5g!'cO+!#3H9S;!&}n%;IQ1f!$vC%!w}%|Q1l!'b-&jQ1k!#<G-g01]oS;Jf~!#4q%K!#Lr%~O!#_h%!s>&L!s4&:?p+01A!s<&M!$Uf,!tS$N!#=@4f5!,fJ$;O!$F-u:nQ5!,bg-!#S3K;P!tY'2Q2Ef1O2!#S:8;Qf0Q1kQ1ifl!$o]+]!$o]$6!s6$]!#?W@!sJ%!'bk05J!+1C&!+1:3;KQ!vd7Q!v]$Q!+/V%!tAR!$:zN;;!}D~!}D~!}Dj;!#Fr&:?f{!{L&Rf0O6i2^1E!yS$^f!sP$7!#5g,!#?F59!#?F29!#?F/9!#?F-!sK,R!sr8R!sr3R!sr0R!sr+!#@8C|!uI&S!#7;C!#}F~!#}F~!#}Fg;!%wB1Q;!$ya,!$xC1!#7X-!'qwE;J!#6?-U!#6U$!s9$O2S;VQ!#6h1C!#G|%!#6e0W!#3#<!#oP&^Q1Xfo!#]Z/!#4WU!'o{=;UQ!tV>!'na%!#4Wf67!}D$}!vQ&Xf0O6!}?8S!|53S!|50S!|5,!sI,X!sZ3X!sZ0X!sZ&!|gD!#<-&Y!|gDZ!|g~!|g~!|gjZ!|g3Y!wG%!$s$';HQ;C!'}`>!#J'9S;!%sX%;[!%8T+!#A7'2Q!-6++GO2S;\!#lq'1zQ;\!}Y6!}0%S;]!}Y,CO2!}V3E!}V8^!{~<!#A02!'y%Vs!%Zh'!#@w8Q1z!'3d/!~VV!w=+!$u}+;_Q!+KE-!vd$`O2S;a!vg&;_Q;`!vg1]Q!v%~2!+JJF;_!'{|';b!v+W!#ArOD!~:~!~:~!~:jD!#Ar+p+01@!|O&c!#7W;Y!#6j/Y!#6j&!sG,c!sG0c!,40$!#71?;M!#7#C!$%]~!$%]~!$%]g;!&'U1Q;M!w&&!$q%&;HQ1|Q!-$\4!#5l$D!xC$!#5i+DO2S;e!#5l2F!#5l5!~f<!${O%!}NI1UO4S;f!}8<!$_9~!$_9~!$_9g;A!}81B!}8&g!}82!xh+!|^%!$gQ&;HQ!vx>?!vx~!vx~!vxj?!vx'!vk3n20!#?n$10211000!s'$i2_2H!#Zr$_!sL=!sFP1!sF72124!#5gA4Q;;Q!#gr2!,uF6!#uc0;=Q!--a';h!%>Y5NS;iQ;i!sqG@!sq-j!sq7!xm$!#g\=!t7$!s{2!#gW&;CQ!,Ng+!#gG<!t180Q66!s?$!#g?3Q;i!#96:k!{o~!{o~!{ojk!#xcBj!#t-%x!#mv0l!#t-?l!#xc-!'@O9;!'MkJ6<Q6=Q!'<$/!#xcH69f}O2Q!';v+!+5v0!s6$3S;m!t\$m!#xc/!#A#$!sF%n!sF$nO!&4C>A!vD&z!vD1o!vD@o!#=R0!sn%!tB%p!#7m%!+61$6D!tI:!#xl'}!tF1!'gm?;q!#xl,!$&6&6EQ!$^#7!'Ki+3S;rO!$^#0!sC+Q!$^#'|O2S;sQ16f|!#Js%t!$HaQ!#?}$1GO2!s0$fp!$^3{;e!t0V!$^/Q6FQ;rO4S;u!#3m~!#3m~!#3mgu!#3mA69Q;rO2S;v!zx@v!#3^-!'?b<;p!#3aJLQ6MQ!';;/!#3aIIp!';;%!';-/!+5K/!s9+3S;w!te$w!#3j3D!sF&x!sF$x!#3j?!%pg&~!~J1!'#P?;y!#3j4E!tB&z!#3j&!~,$6T!#3jA!#EX$!tI0{!tI@{!#3m,!$,[&6U!#3m7p!'K9/3S;|!#3p0!sF0Q1|Q;V!#30%A!#3l%}!#3lUH!#3l'Hft!$jy~!#Mr$H!t:X!#3vRVQ;|O4S;~!#3v~!#3v~!#3vg~!#3vBIQ;|O2S<!$6{?<0!#@V/p!'>R:;z!#3vJ\Q6]Q7!%,WT6Yp!':'%!'9v/!+5&/!s9+3S<!te$<1!#3v3H!sF&2!sF$2!#3v?I!}R,C!~V0<3!vS@3!#3y4I!tE&!,=L&!+5C$6d!#3yEF!tI15!tI@5!#@h6e!#3y;!%zV,S<6!#3y4E!#@n3!s<$O2S<7!#3J%E!#4-$<8!#4-UL!#4-'Lfx!#4-~!#4-$L!t:X!#4-RfQ<6O4S<!'0O~!'0O~!'0Og<!'0OB6YQ<6O2S<!&4z?<:!#@~3!'=~7<!,AEJ6kQ6lQ!'9W/!#4-H3Ip!'9W%!'9J/3!#@~2!s9$3S<;!te$;!#4-3L!sF&<!sF$<!#4-?M!}_,G!~c1=!vS@=!#4-4M!tE&>!#dF&!#A%$s!#4-E!&&\0<?!tI@?!#A%6t!#4-;I!#4--@!#4-4I!#4-7IO2S<A!#3J%I!#4-%B!#4-UP!#4-'Pf|!#4-~!#4-$P!t:X!#4-RuQ<@O4S<C!#4-~!#4-~!#4-gC!#4-A3IQ<@O2S<!'5V?<D!#A63!'=R7<>!#4-JyQ6zQ8!%c<T28p!'9'%!'8v/!+5,/!s9+3S<E!te$E!#4-3P!sF&F!sF$F!#4-?Q!}_,K!~c1!%F\?<G!#4-4Q!tE&H!#4-%!+5F$72!#4-E!&,u0<!'y/?<I!#A65!+5m'9Rp!'Hx$!#~B'<JQ2KO!&+L~!$l<SwQ!+6+'!$CAI<K!tg&:6!/4n%K!#tX,!$CA+<L!#4;&!v$&T!v$/MO2Q<Mf}!#5]O!$kOL77Q<JO!$QW-<N!#4O~!#4O~!#4OgN!#4OA28!{i,!&?20<!/6f?<O!#Ai3!'=Y7<H!#4aI7=Q7>Q!'92/!#4aH7:p!'92%!'8}/!+2f/!s9+3S<P!te$P!#4a3T!sF&Q!sF$Q!#4a?U!vS,O!vS1!%F9?<R!#4a4U!tE&!+jO&!+3#$7E!#4aE!&+T0<!':U?<T!#Ai57F!#Ai;!&;5,S<U!#Ai4Q!#Ai7QO2S<!#[y&Q!#Ai%W!#AiUX!#Ai'Xp+01E!#Al~!#Al$XO2S<X!t@Y!#ArQ7GQ<UO4S<!&Ge~!&Ge~!&Geg<!&GeB7:Q<UO2S<!%CN?<!'=6I<!+nVJ7MQ7NQ!'8l/!#47I!tK%O2Q!'8_/!+2[/!s9+3S<[!te$[!#473X!sF&\!sF$\!#47?Y!}h,S!~l1!&GF?<]!#474Y!tE&!&GD&!+2k$7U!#47E!&#e0<!%@A?<_!#Ar6V!#47;!&9L,S<`!#474U!#477!,vd$!sF&!%TyTp+01\!#4m%a!s3$p+01I!#44~!#44$\O2S<b!t@Y!#44RWQ<`O4S<c!#44~!#44~!#44gc!#44BJQ<`O2S<!'BM?<d!#AE3!'<m7<!&E>J7]Q7^Q!'8F/!#44IZp!'8F%!'89/!+283!s9$3S<e!te$e!#443\!sF&f!sF$f!#44?]!}e,W!~i1g!vS@g!#444]!tE&h!#44&Z!s+$e!#44E!%}Y0<!+,\?<i!#AE6!+2l&1!$BH,YO2S<jQ13!s3$!%L;$<kO2S<l!+39-!s4$!s/$jQ<k!#3uU`!#A$'`p+01M!#3rt!%LU-!t6$!t=[!$Qb$!-yXL!-x@%!u;g!-vu%!toDO!%<lN7g!xJ%!+7Z1<m!#5o~!#5o~!#5ogm!#5oBZ!}1,!&=a0<n!}1@n!#C73!'>77<h!#6%JmQ7nQ!':'/!#6%Ijp!':'%8~!#6%'_!+334!s9$3S<o!te$o!#6%3`!sF&p!sF$p!#6%?a!vS,[!vS1!$8Z?<q!#6%4a!tE&!+yL&!+3@$7u!#6%E!&$I0<!+4c?<s!#C76v!#C7;!&4C,S<t!#C74]!#C77]O2S<u!#5b%]!#BY%v!#6FUd!#6F'dp+01Q!#C:~!#C:$d!t=[!#C7RwQ<tO4S<w!#4F~!#4F~!#4Fgw!#4FBjQ<tO2S<!%Fh?<x!#C73b!#447!+}PJ7}Q!+3#&i!'GF$!z6N!#4>%z!tU$!#L%'b!'Qn%!#4H%c!+2y4!s9$3S<y!ty$y!#4H3d!sF&z!sF$z!#4H?e!}y,_!~}1!$95?<{!#4H4e!tE&|!#4H&zQ10Q86!#4HE!&#e0<!&Q@?<}!#CK587!#4H;!&5R,S<~!#4H4a!#4H7aO2S=!#3d&a!#4H$=1!#4HUh!#4H'hp+01U!#4H~!#4H$h!t=[!#4HQ88Q<~O4S=2!#4H~!#4H~!#4Hf=2!#4HBzQ<~O2S=3!{<?!sD$!#AV0f!#4H7|!#4HI8>Q!+2m&m!#4HY!+2j$f!#4H'f!#4H0g!+2g4!s9$3S=4Q1qQ=4!#4H3h!sF&5!sF$5!#4H?i!}y,c!~}0=!'Bh?=6!#4H4i!tE&7!#4H%!+2t$8F!#4HE!&$`0=!'Ba?=8!#Aj58G!#4H;!&4n,S=9!#4H4e!#4H7eO2S=:!wY&e!#4H%;!#4HUl!#4H'lp+01Y!#4H~!#4H$l!t=[!#4HRHQ=9O4S=<!#4H~!#4H~!#4Hg<!#4HA8;Q=9O2S=!$7X?==!#Aj3j!#4H6=7!#4HJNQ!+2[%21!#4HZK!tU$!#4H'j!#4H0k!+2U4!s9$3S=>!ty$>!#4H3l!sF&?!sF$?!#4H?m!}y,g!~}1@!vg@@!#4H4m!tE&A!#4H&K!s+$V!#4HE!&+`0=!&So?=B!#Aj6W!#4H;!&5i,S=C!#4H4i!#4H7iO2S=D!wY&i!#4H%E!#4HT20!#4H&2!t\$]!#4H~!u1$20!t=[!#4HRXQ=CO4S=!%WN~!%WN~!%WNg=F!#4HBKQ=CO2S=!$7r?=G!#Aj3n!#4H7A!#4HJ^Q!+2N%25!#4HZ[!tU$!#4H'n!#4H0o!+2H4!s9$3S=H!ty$H!#4H22!+#B$S=I!sF$I!#4H>2!~}-k!~}1!+H$?=J!#4H321!tE&K!#4H&[!s+$f!#4HE!&,j0=L!tI@L!#Aj6g!#4H;!&9i,S=M!#4H4m!#4H7mO2S=N!wY&m!#4H%O!#4HU4!#4H'!#P4%!#4H~4!t6$!t=[!#4HRhQ=MO4S=P!#4H~!#4H~!#4HgP!#4HB[Q=MO2S=Q!{<@Q!#Aj222!#4H7K!#4HJnQ!+2<%29!#4HZk!tU$!#4H&22!#4H/23!+263!s9%3S=R!ty$!+MA324!sF&S!sF$!+MA?25!}y,o!~}1!$9w?=!+MN425!tE&!+MN'k!s+$v!#4HD22!tI1!'Yc?=V!#Aj6!&OQL8xp+021O!$E,-=!-#<~!-#<~!-#<g=!-#<B8k!wq,!%uH,S=XO2S=!,:W?=Y!#>J226!}$8!+N/J8{Q!+-x%2=!}$Z1=!tU$!}$+6!}$'!+-m>27Q!ue%!$:^?=!$:^%!uAG!$P$9!+-c$93f!%O3'O4!+-`~!tR$;O2S=[!+-[G=[!+-[bQ!+-/+2>!+-/1!#<'B!+-/%!so$!'yO01!'y{M1!'z{M!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~~!s~Ai2`2H!%]Q$!$Jk$S!s+$!&Ja$RQ9L!#;$$V!s+$Wf:!%LO$!sT%012Tf9!s8+!+#{/212T!s0,!s@'f2!0fb%12R!s~/!s+$!'|d$Kf3f2f1f0O4n2002!'}2$0102014112K!s7&0!'}g,!'zB+0Q9=O!++q;:Q99O2S=!&fM?=\!#Bg'!%M}&;Q9<!t'$2^!sM+9=O2!uU&!uA%1!st$!t;'!#PX/f!#Ee%!uM$3O!+/8B8Q9CO3S=]!u@=?!sQ&9Q9F!#E3$^!uJ@^!uJ%S=_!uM%!#F_%!sw'!#Qz%!sz%6!s-&!'{H$3S=`O!+/2=7Q9BO3S=aO3Q!+/$5!+-L$=]!+-L,=_f0!#;7%!+-F?!+-14!+,}&>!s-&:f9!vm'!sL-!+,u&!vB';f!$|$$!++>0!sT'EQ!+,+'@!s-&<f;O3S=b!+,36=b!+,-39GQ!++H'!%I1&=f<O3!++L1AO!++L+B!++L/CO!++L&!%S6$!++L-!s~&f@!wR%cQ9AQ!++C<N!sV&!t^'Df!y`$d!xk%!&bm?=e!#KG,!+&&'!{j+!++91!vP&f?!u]$0Q=!-?a$1!y1/B!ui%!tl'!$F-%fGO2Q16fGQ1!++ABO!so&!%3C%fEfDO3S=f!uD%!$I,?=g!uD7!++H0!,H]$fF!tW+!}k1CfB!}aDFfEO3S=h!}`=!$s?%!+-]'Gf!#bl%S=!$Is?=!$Is%S=j!}i?=d!}S9=f!}F@h!}F/j!}FcLfK!}<<MfL!}2GNfM!|}6fM!||@OfN!|r2O!|r-P!|r0Q!|r+R!|r3fRO3S=k!|hA!'MZ+!s-%Vf!'%g%S=!%We?=!%We%S=mi2a3Hd!17r$ai2b3Hx!z^%b!|v<fQ!|l%k!|l-fS!tf,!{1'!/Sw+!|bC!$Cb%f[!s-&Wf!#Vw%S=!$G8?=n!|_-a!u,'!|_1T!tT%T!|_3fTO3Q9NfZQ!+6%'!+fr$fZ!sQ$fCO!+6%2Z!'l[$=oO!s;$=o!'|@&9NfW!sm,W!sm%W!sm%2!sm'9eQ13Q9d!s[+Qf\!0;T$!t1'9Rf\!$xA,=p!so$Q=p!u2+!+'Y&YfXO3S=q!%WP+YfXf4f3O6!sw/1WQ=qO1S=r!sp&r!-|m'`Q1W!yT'fYO3O1S=s!+Wb$!sd%gQ1hQ=sO1S=t!sd&t!&BH'!+8+0g!+8+1!s6$3S=uQ1qQ=u!#^s/fh!sC&v!sC$vO!#^p:f!$-{%fc!s-&_f!#>o'!->V?=!$@v%!|v+i!t@&x!#^k%!+80Jf!s-&bf!&}N%S=!%QA?=y!zL-!#l6&1{!#l67faf`O3S=zO!%\_0af`!#k|'!/-j,!';ZU!$;{$fhfC!#UK&i2c!&CM$7!s6$c!s+$!#U[$F!s2-!%u-$c!#kqTfh!t>1!t4GO4f;!#kgL22feO1Q=zO4S=!&c2~!&c2~!&c2g=!&c2B!+;I'eQ=z!z{%!&c,?=!&c,1jf0fh!#ap3x!#apI!+;D&qf7!&=&1!z4C!#4+%!#5[$f!$-]$f!$-Z,fk!&[&,!#3['!s;,3S=}!ty$!&cJ1l!sH/~!sH$!&cO=!$-]%fg!#42&f!-]t%S>!%SV?>!&cS2m!tE->!&cX&!&3Z'!+;EF!%n]&ff!#G2%S>!&ca?>!&ca6!+;I1i!++A2>3!++6$>4!#4V2efdO3S>5O3!xgH!+$:03Hfp!#;z$>6O2S>7Q>6fE!x~P!#5p'efd!#5p+!-~^+!#5pU!$=K$flfG!tXP!#5fN:b!t,SO4f?!#5_>!+$xBiQ>5O3S>8!+:x<>!%Qh~!%Qh~!%Qhg>!%QhB!}L'>!{o$!%Qm?>!,[90f!$0A7>!%xMJ3YQ3Zf0fu!#pr3!#6'I[f!$0;$f!$08,fo!+;-1!s6$3S>;!tj$!%Qo0!'%z$3S><!sC$!%Ql<fq!z,&!#tT%fgff!#4D&!$A8?>!%Qj1fq!t@&!%Qg&!+;2Jn!#5m&f!#QB&>!%Qh?>?!#Bs5!+;6?m!#5s3@O2S>AQ13Q>@!#5~%BO2S>C!si5>!t`$DQ>4O2S>E!uc%Q2<Q>@!sB&FQ>FO3S>GO2S>HO!#KW,hO3Q1|Q>CQ>H!s/$AQ>!%RTH9uQ!+9J,t!#6q%!-cB%>IfI!#5?s!#860>!t6W!$uc$>EQ>G!s/$DQ>4!udS>6!uZ&6fH!uZ|!#:U$H!uRR!+9|$>F!+9|$fC!#8%\!#?s&ifhO3O3S>J!+:#<>K!#82~!#82~!#82gK!#82B[Q>JO2S>!$<??>L!#G20r!#8,7!%UiJ3oQ3pf0fy!#8,Y3lf!#Tm$fr!#8,,s!+:51!s6$3S>M!tj$M!#8,0t!sC&N!sC$N!#8,<u!z%&o!#85&f!'Di%S>!%K[?>O!#8,1u!t@&P!#8,%!+:9Jr!#85&f!$|4%S>!$8t?>Q!#Fl6!+:=0qO2S>RQ13fq!%,\$>SO!#e/3mf!t~$T!#7&%RQ>S!#E-Rx!#E-$xfa!#E-t!'S0/x!t4UO4!#Gp+mfl!#Gp+!/+{+!#GpUt!uh%tfO!#Gp{!tt%t!t4UO4fG!'k=M0fqO1Q>TO4S>!1KE~!1KE~!1KEg>!1KEB!+:8'qQ>T!}Y%!$>C?>!1KE1v!#6L7P!#6LI46Q47f0f}!#6LY43fv!{Y%v!#6L,w!+:A1!s6$3S>W!tj$W!#6L0x!sC&X!sC$X!#6L<y!vG&s!#6T&f!#h~%S>!$<w?>Y!#6L1y!t@&Z!#6L%!+:EJv!#6T&fqO3S>[!tJ%!$#P?>\!#GV5!0zY1!xm&fpO3S>]O2O2S>^Q!0z]8fs!#ZN-!&K{6!#4$$!#751sfrO3S>_!u}'!#Wc%fr!st/!s^0>[O3S>`!y[G!$=d9!%ffl!+k8$!+Il'!,D6O:6Q13Q9b!uU$!%fd4!#5i'yO2S>afyfTO3S>b!{oN!#8W'rfq!#8W+!#?J+!#8WUy!s\$S>c!t^%!t[N!#8ZKQ!uZOO4fLO6S>dO!+A7&!y0I!+A7&!u+C>d!+A7a!&Ty$>^Q3G!+A@%4JQ>]Q14O4!|?D!+Aq&Q:?fu!&bX$1Q!+Ag+>]O4S>e!#:c~!#:c~!#:cge!#:cA!+Ab'uQ>]!#5m$f!#5m?f!#J10z!#:c7Z!#:cJSQ4T!%#?$B!#:fZPf!-=g$fz!#:f,!'18$!#:I+!s6$3S>g!tm$g!#:f0|!sC&h!sC$h!#:f<}!vJ&wQ!#77$S>!$+T?>i!#:]1}!t7&j!#:]&!+AiIz!#:e&f!&M4%S>!+p_?>k!#J'5!+Am:!#=3&uftO3S>lO3S>m!#w41yQ>lQ1|Q>aQ>!'v7P;}p+01A!/w#1!#G?n;V!t0V!#I}-uft!#8L+!/5m+!#8LR;tf|fW!u]}s!t,SO4fOO6!+BWO>mO4S>n!#60~!#60~!#60gn!#60BPQ>mO2S>!&`A?>o!#Ic0~!#5~7j!#5~JaQ4b!#5~$F!#5~Z^!'Hi$6f~!$sM0@!+Bk0!s9+3S>p!ts$p!%$o3A!sF&q!sF$qO!%$o>!$9=&{!#6:&f!&Z9%S>r!v_@r!#6;0!sr%!tF%s!#6>&!+B{I~!#6F&f!$,p%S>!,rm?>t!#Ir6!+C#9!#8c&yfxO3S>uO3S>v!#6>1}Q>u!#3j+}O2S>wQ!-}>$GO2S>x!#3pO<8p+01Efm!#3s{<7!t0V!#6R-yfx!#8~`[!#8~~!t0UO4fS!#6JOiQ>vO4S>!+{V~!+{V~!+{Vg>!0srC^Q>vO2S>!'qU?>!+{V0p+01C!#6M7s!#6MJoQ4p!#6M$J!#6MZlp!'=n%!$~G$C!#6S0D!+Eq0!s9+3S>{!ty${!#6S3E!sF&|!sF$|!#6S?!$H#%!#7R$!#6^%f!vD&S>!%Qi?>}!#6V4F!tI&!+|-&!+F+I!un%!#6a%f!s~&S?!$27??!+|564w!#6Y9f|O3S?1!#6L2f|Q1|Q>wQ!#67Y_!#67~!t0UO4fW!#3aMxp+01BO1Q?1O4S?!%RP~!%RP~!%RPg?!%RPB!+I'&!vR$Q?!$}C$?3!za@3!#CA/p+01G!#3u7!+y6K|Q4}!#3u$N!#uRZ=!tU$!#3u'G!#3u0H!+IF0!s9+3S?4Q1qQ?!%R]4I!sF&5!sF$!%R]@!%5J,D!#4$,f!&jZ%S?!%Rd??!%Rd5J!tL&!%Rd&!+I\I!uq%!#4'+!{p%!tS&!%Rn??!%Rn6!+Ii0p!&jV$S?9!%|Z%F!#u|$?:O!#em2!tF$p+01AO3S?;!#v&$?9Q?:!#4>O!x:%M!#D3$?<!s3$fu!#4Kt!%|f2MO2S?=!t=V!#Ci,!uy,Q!%:|-!/7D/!#SIR<!sw$Ifc!#7F|A!t0VO4f[!#7FL57!y_%1Q?;O4S?>!#7F~!#7F~!#7Fg>!#7FA!$1S&!|~%?;!~%%!$:$???!#D=3K!#7F6?!%U[J5>Q5!%b}%R!#7FY5;!tU$!{c+K!#7F0L!+MN0!s9+3S?@!ty$@!#7F3M!sF&A!sF$A!#7F?N!vb,H!#7Q,p+01!&`m%S?!%TB??B!#7I4N!tO&!0Gz&!+MgI!ut%!#7T+!{s%!tS&!&az??D!#DI5!+Mt3p!&mt$S?E!w1&J!+Mz$?FO2S?G!sN0!s9$H!sN&F!sN&IO2S?J!#7y,p!&MC$Q1|Q?GQ?J!s/$EQ?!2'HH:oQ:pf0Q<Wp+01Qfy!#4jtrQ:sf0Q<V!t0V!#rV$?HQ?I!uEP!#:+&g!uE|!#9w&!t0PO4O4f_!#71KU!y7$!xy&!xV%4S?!$=q~!$=q~!$=qg?!$=qB!+K]&p!#D#0F!|5&!~#%!$>5??L!#Gg3O!#7G7!0NsJ5\Q5]!#7G$V!#7GZY!tU$!#7G'O!#7G0P!+L/0!s9+3S?M!ty$M!#7G3Q!sF&N!sF$N!#7G?R!vf,L!#7R,p+01!%[~%S?!$>V??O!#7G4R!tO&!$>Y&!+LHI!ut%!#7R+p+01!%Yj%S?!$>b??Q!#Gj6!'/[<!xh$IO3S?RO!%Xk3!sC%!#Dj/!/9L/!#DjS!#6~%k!#Dj|V!t0VO4fc!#DjMfp+01NO1Q?RO4S?S!#4X~!#4X~!#4XgS!#4XB!&\&,NQ?R!{%%!%Tr??T!#Dj3S!#4I7!$<5J5mQ5!/Oh%Z!#4IZj!tU$!{c+S!#4I0T!+P00!s9+3S?U!ty$U!#4I3U!sF&V!sF$V!#4I?V!vb,P!#4T,p+01!-7v&?!19i??W!#4I4V!tO&!1zg&!+PII!ut%!#4T+!{s%3S?Y!tV%!%Q=??!,%E65vQ;3!'iK%R!'iK$?[Q;5!s6'Q!+PB$!'s@+?[!+O+1?[!$n8+!s<1[!s72!'sx,?[!+P=;!uZ%!tX%\!t:3\!t:8\!t:3\!t:0\!+P@M!yT%!tL%]!#4'1!+P>'!1$j$!$@1,!y3$!wX$O3S?^O2S?_O2Q1hQ1WQ?^O1O1!$6`8O1Q?^O4Q!+P`?Q!+P[%GQ3H!v<%!$an1?`!2]e5?`!tp%!x8$O2S?aO2Q3RQ?`!$8E,?a!t^3!sU%3O2!s1'4S?bQ?b!ta3@!ta0R!ta4c!ta7c!ta,QO2S?d!ta&c!ta/d!ta7Q!ta,Q!'hA9!'iL+!u#8!+Q}5!x02R!t7&S?eO2S?f!#G8$R!x$=e!'is;!tJ1!0}='!yO8Q!yT$O3S?gO2O2S?!yL%gO1S?i!0}j6?g!tF&!'jz4!yN@Q!wk4j!wk7j!wk,!{m$k!wk&j!wk/k!wk7P!wk,P!tq&!'lT4?l!#=J~!#=J~!#=Jgl!#8[0Q?]!+TdS!#4D??f!#4#+eO1O1S?m!{$@S?n!#4,PU!y]4o!y]7o!y],TO2S?p!y]&o!y]/p!y]7T!y],TO4S?qQ?q!#4,@!-+h3?r!ta7r!ta,SO2S?s!ta&!$OR-?s!ta7S!ta,S!#4,D!u#7!#4,DT!t7&S?tO2S?u!#4,$T!x'=t!#4,gSp!#8@$S?v!#4,$w!yR$vO1S?x!#4,7vO4S?y!#408S?zQ?b!~Y;!%5`~!%5`~!%5`g?!'e\'012UQ?hQ!+\;=hQ?x!#>s:S?|O2Q16Q?|!%@v'!tA'?vO!$Wo+!s|'?mO2S?}!sY$m!#`t%~!s\0eO3S@!s[$?}Q?~!#IP/!+3e$X!#AK$@1Q<X!+3[2Z!sB&!+BL2@3!#J55!+3a$;PQ!+Z_$6!#4[%!zN+Zp!&D_$S@4O1O1S@5!u$$Q@5fn!#J[&i2d!%>_$!%_n$d!#Je@!sJ%!uJ0@1Q!tk=!$ZT[!,}Q<:q!+^I-q!-wVQf1Q2FO2!,/E7!#te%gQ@5!vC2!v9M!#td1!#A>$!#Vx/RO2S@6!#N>%R!#w6$@7!vqM!#wx1!%L#$S@8!s3$!'kL1!x<r!&K`4ZO2S@9!tI\O4fkO6S@:O!+ah&!|H%!+ah4!v1BR!ueN5SO4Q@:!$[S^!#>g'?hQ1hQ?i!#K[>gO4S@!+bO~!+bO~!+bOg@!+bO,p+01U!#5;%<!+G[:?]!#?,'3!s<1!#QS0]!#QS/]!+bM7@<!sr7@<!sr2@<!sr/@<!+bMKp+01V!uG&=Q?nQ!#=M>@!#}8~!#}8~!#}8g@>!#I$1@!+}S+3!%GN4!#I2_u!#I2+tO1S@?!}Y?tO4S@@!#I2PW!#GO2@A!#GO5@A!#GO+VO2S@B!#GO$@A!#GO,@B!#GO6VO3O2S@C!s4'4S@DQ@D!#I5@V!td4E!td7E!td,UO2S@F!td&!-lO,Q@F!td7U!#I5+U!#I5C!u#8!#I5DV!t7&S@GO2S@!+#I%V!x-<@G!#I5gUp!#MH$S@IO2S@JO2Q1WQ@IO1S@K!#I56@I!#V<:S@LQ?q!~c;!2jZ~!2jZ~!2jZg@M!#I20!1bp>!w=6S@!/vc$Q@N!%c^'!t7'@I!#I$34Q@?O2S@O!sY$?!1]a$@P!#I$/tO3S@QQ1|Q@OQ@P!#I$5!#Hd&RQ@9!#I$2\!+U]5S@S!#CEE!#Hz/\p+01[O3S@TO1S@U!tx$Q@Ufq!#CXbRQ!t\=!#Hnu!,QQF!2/G%Q5OQ1EO1O3!,Qa&@V!#IS,@V!#ISU!,+P$f1!3lN2!$|y1Q@U!v}\!#IZ1!#Vk$!#IZ/!%n>$!s0$!#yT4!wW@!#yZ+!'Lx$fv!xm~!#yf,b!t<\O4fmO6S@WO!+vK&!|Z%!+vK4!tYA!+vK%!#I:NW!#I:P?!$]w~!$]w~!$]wg?y!#HS0W!#5&%!+ya;@=!#GI2=!#GI/=!+ya5@!+ya2@!+ya/@!+yaJp!#Xu,YQ@@Q!#<>?!+yd~!+yd~!+ydg@!+yd2@!+yd2!#Gqa@H!#Gq'@G!#v~?@GO4S@[!#GnPY!#F03\!#F06\!#F0+XO2S@]!#F0%!%|',Q@]!#F06X!#F0+XO4S@^Q@^!#Gk@X!ta4_!ta7_!ta,WO2S@`!ta&_!ta/`!ta7W!ta,W!#GkD!u#7!#GkDX!t7&S@aO2S@b!#Gk$X!x'=a!#GkgWp!#L%$S@c!#B{$WQ@cO1!#Ge7c!#Ge<dQ@D!~M;!%5<~!%5<~!%5<g@e!#Ge/!xn-@JO2S@f!#Gu<!#8D$!xn8S@g!#G|%!-I^$!#G|/c!#G|4p!#R,&h!#@v%V!#be%i!s`0GO3S@jQ1|Q@hQ@i!#H$5!#Gd$S@kQ<b!#H$2^!#H$7l!#dGI^!t`&m!s3$!+Ce1!#A~UkQ!tI>!#dG3^O2S@n!tI\O4S@o!#E</!#Rr$Q@ofoO6S@p!#BL$;aQ!v~%!,,n4!u#A!,+V%!#BLNp!#d`_!#4_&@f!u?%!#45;IO4S@q!~A~!~A~!~Ajq!#C00Y!|2&r!#C0;!,,:/@!,,:4@r!sG0r!,,:E@2Q@[Q!#7-?s!wk~!wk~!wkj!0h+1Q@2!,,:1!#BUbb!#BU+a!#BU@a!$:UR[!#@o3t!#@o6t!#@o+ZO2S@u!#@o%t!#@o-u!#@o6Z!#@o+ZO4S@vQ@v!#BR@Z!ta4w!ta7w!ta,YO2S@x!ta&w!ta/x!ta7Y!ta,Y!#BRD!u#7!#BR;@4O2!#B=$Z!wk=4!#B=gYp!#FP$S@y!#B='y!#B=9y!$::;@^!~2;z!~2~!~2~!~2jz!#B:-S@!&Be$3Q@A!+Gz%!s]&p!#Fa$!#@]5]Q4PO2Q<u!#@Z2_!#@Z5!#=3;!&5g2!sg%3IO2S@|O2Q@|!#ZGVfpO4S@}!#=FI@Q!#n8/!+jW~!+jW~!+jWg@~!#=#0[!#=#$A0!,9%7@2!,9%1@{Q!w==@!,G5~!,G5~!,G5g@!,G5'!vk3n20!#5#$10!,9%/e2H4!sL$e!sL=!sFP!,9%Y?[!#=U@!#7^1Np!'~6$SA1!#7^$hQ1WQA1!#=o?A1!#=o5!&+h<?gO3Q!,9}9A2QA2!sb?^O3Q!,9nW!t$%!#;qD?_O2!%c}+?^!%c}/!uq4?^!#;u^?Y!#;c&?Y!#;c8?Y!#;c;!vC>Y!w#<!#<>9A3!~<~!~<~!~<iA3!~<'1!$dD9j!$UI,QA!%:P$A!0{p?A!0{p%!$qg,W!$dD7!3V]J6<Q6=!#Xk$^!$dDY69!tU$!#rS'W!$dD0X!,;i0!s9+3SA5Q1qQA5O!$dD2Y!sF&6!sF$6O!$dD>!++H,T!}~$O2SA7!vb@7!#L&0!sl%!t@%8!#:V%!,;jI!ue%!$Fi$SA!/9_?A!&Gs%!$qI/!,;h9p+01V!$G2$A:O!$qG3VQ?e!#\D8!$ir;!#vU&vp+01]p!%'p$!xXN!t3G!#vL'u!t3Y!$D';@6Q!$Ci1!u^C!zG%Y!%yG$+01Yfs!ue}j!t0V!$CA$!+o%MFQA:O4SA!$A@~!$A@~!$A@gA;!#6PA69QA:O2SA!/@b?A<!#6C-!y7$[!#6C6A8!#6CJLQ6M!#6C$b!#6CZI!tU$!#6C'[!#6C0\!,>E4!s9$3SA=!ty$=!#6C3]!sF&>!sF$>!#6C?^!#pG,Q?t!#4}$!%=1?A?!#6C4^!t@&@!#6C&!~+$!,>CG[!#k-%SAA!tD@A!#6C,!$s@&!,>>=Z!#kK$AB!#6C4ZQ@GQ1|Q@9Q@!,0wP=1p+01ap!%&l$!xXN!#3\N=0!t3Y!#6C1!#jV%!#8{^fw!#8x~!t0UO4fo!#69OVQABO4SA!+~<~!+~<~!+~<gA!+~<B6IQABO2SA!%C@?A!+~<4_!#697@!#69J\Q6!%8?%f!#69ZY!tU$!#69'_!#690`!,@`4!s9$3SAE!ty$!+~P4a!sF&F!sF$!+~P@b!$?k,Q@a!#4s$!'mW?A!+~K5b!t@&!+~K&!,@[M_!#6D,p!#hK%!tS$!+~U?A!+~U6!,@e=^Q@4O3SAJ!#6H4^Q@4Q1|Q@nQ@m!#6HP;p+01ep!%+k$!xgN!#6HO:!t3Y!#6H1!$g4$!#9$_f{!#8}~!t0UO4fs!#6HOfQAJO4SA!%G}~!%G}~!%G}gA!%G}B6YQAJO2SA!%Ga?AL!#E[3c!#6H7!,#{J6kQ6l!#6H$j!%hJZI!tU$!#6H'c!#6H0!'6F$!#6$/!s9$3SAM!ty$!%Ga4e!sF&N!sF$!%Ga@f!#3t+`Q@!&S-$A!%GR?A!%GR5f!t@&!&_,'!#E[$!,BuFc!#6S,p+01!'5S&A!%GR?A!&_66!,C#=!#9#,^p!++#$SARO3SAS!#6Z4bQARQ!$M2-bO2SAT!wf&!&L`$SAU!#4<PEp+01ip!$|\$!y;N!#4?OD!t3Y!#6t1!v@%!#9Tc@!#9T~!#9T&@!#6zQw!#6zOuQASO4SA!3Y7~!3Y7~!3Y7gA!3Y7B3IQASO2SA!%FG?AW!#FD3g!#6z7!%J:J6yQ6z!#6z$n!#6zY!,Ed$g!#6z'g!#6z0h!,En4!s9$3SAX!ty$X!#6z3i!sF&Y!sF$Y!#6z?!#hX,d!#7,,p+01!,%:%SA!%Hb?AZ!#714j!tO&[!#71%!,ExMg!#7<,p+01!'8Z&A!&_p?A!&_p6!,F&1f!$03,A]!,F&%!#7K4p!+-w$SA^!'7,I<KQ!,D<3m!t:/_O2QA_p!#4<S!#8]/!te$Q1|QATQ!#8E\D!#8E~!#8E&D!#5eQ{!#5cL77QA]O1QA^O4SA`!#5h~!#5h~!#5hg`!#5hA!,Fs-fQA!#p/%!/Lc?Aa!#Eq3k!#5u7[!#5uI7=Q!2Rg%22!#5uY!,Fx$k!#5u'k!#5u0l!,G&4!s9$3SAb!ty$!1KR4m!sF&c!sF$!1KR@n!vb,h!#6$,p+01!,0b%SA!,0B?A!1Ki5n!tO&!1Ki&!,G4M!+-0+!%uU$!'8`&A!&_x?Af!#F$5!,G>=!#8c,fp+01eO3SAgO3SAh!#F$4jQAg!#F$/jO2SAi!wu&j!#F$%j!#4aO!sb$2!-U`%Ak!s3$p!#X1$!yWN!#4nN!u4'21O2SAl!t@Y!#FB1!vZ%!v:0!+b|/!%ivR=!zQ$!&7t$!#7o|N!t3YO!uV$@!#FYN7GQAhO4SA!,-B~!,-B~!,-BgA!,-BC:QAhO2SA!'ev?A!,-04o!#7b7!1RzJ7MQ!2V/%26!#7bZ!tU%!{Z+o!#7b/20!,JU3!s9%3SAo!ty$!,-D321!sF&p!sF$!,-D?22!#4t+!&Ch,hp+01!'r{%SA!,-N?A!,-N422!tO&!,-N'!,J_Lo!#7m,p+01!'8=&A!,-X?A!,-X7!,Ji<!#:P,jp+01iO3SAtO3SAu!#7b4nQAt!#4N/nO2SAv!wu&n!#4QT!#7_$5!#7_%w!s3$p!#YH$!yTN!#7_W5O2SAx!t@Y!#7_1!vW%Q1|QAiQ!#:YQ!#:L,L!uk|!#:?,L!#7KTD!#7KOWQAuO4SA!$~D~!$~D~!$~DgA!&]=B7JQAuO2SA!&]=?A!&]=323!#7K7!,1GK]Q!2Y+%2:!#7KZZ!tU$!#7K&23!#7K04!,Ml3!s9%3SA{!ty$!&]=325!sF&|!sF$!&]=?26!#4]'2!$Im,lp+01!&z@%SA!&]C?A!&]C426!tO&!&]C&!,MvL23!#7V,!#5g$!tS%B!&]I?B!&]I6!,N$622O2SB1!&PL$22!&PL$B!s;$3Q12QAv!&Pg%n!sA&4O2SB5O!$Y;0mO3Q1|QB3QB5!s/$1QB!#7NV9!#7N$B!s3%p!#Ye$!yWN!#4aG!&Ph129O2SB7!t@Y!$qt$AvQB4!#7;P!#:$+P!uX|!#9s,!t3PO4!#7=$H!#79Kg!yS$!z]%!s,$mO4SB!0['~!0['~!0['gB!0['B!,O0,!#DH-n!|^&!~C%!$HW?B9!#H0227!#7c7!&a'J7mQ!2[a%2>!#7cZj!tU$!#7c'7!#7c08!,ON3!s9%3SB:Q1qQB:!#7c39!sF&;!sF$;!#7c?:!vq,4!#7n,p+01!'$j%SB!$B/?B<!#7c4:!tO&!0[n&!,OXL27!#7n,!xV$!tS'!0[{?B!0[{6!,Ob<!#:Q-2p+021O3SB?O3SB!-;|426QB?!#H0-26O2SB!-;w%26!#7#%!-;wU2=!sb&C!s3$p!#[S$!yWN!#H3W=O2SBD!t@Y!#H30!vZ&!#:]%!uI%2!#K7T!#:Z,T!uu|!#:M,T!#H=TL!#H=OwQB@O4SBE!#7t~!#7t~!#7tgE!#7tBjQB@O2SBF!~8@F!#H=3;!#7X6B!0_ZJ!,R^+2!'D{Z7z!tU$!#7X';!#7X0<!,R^3!s9%3SBG!ty$G!#7X3=!sF&H!sF$H!#7X?>!#4j+!#m5+2!~9$3!#6'&!$>=?BI!#7X4>!tO&J!#7X&!,RhK2!&VG+2!|r$!43j&B!1VE?BK!#H=5!,Rr<!#:F-!#WF$O3SBLO3SB!,&q42:QBL!#7X/:O2SB!,&l%2:!#6t%!,&lV!-gE%BP!s3$p!#[I$!yWN!#7XWAO2SBQ!t@Y!#7X1!#Zz&|QBAQ!#:RQ!#:E,X!#7N|D!t3Y!#7N$P!#7NN88QBMO4SBR!#7N~!#7N~!#7NgR!#7NBzQBMO2SB!3<e?BS!#H$3?!#7N7J!#7NI!,Ud+2!'FKZ8;!tU$!#7N'?!#7N0@!,Ud3!s9%3SBT!ty$T!#7N3A!sF&U!sF$U!#7N?B!#4`+<!#7Y,p+02!$nC%SB!'lx?BV!#7N4B!tO&!1^}&!,UnL2?!#7Y,p+02!1o>&B!0WZ?B!1_26!,Ux<!#:<-:p+029O3SBYO3SBZ!#7N4>QBY!#7N/>O2SB[!wu&>!#6j%\!#7NU!-je%B]!s3$!#Sm$!#7N~!u4$EO2SB^!t@Y!#7N1!vZ%Q1|QBNQ!#:HQ!#:;,\!#7N|Q!t3Y!#7N$T!#7NOHQBZO4SB_!#7N~!#7N~!#7Ng_!#7NA8;QBZO2SB`!~-@`!#Gv3!'GL7B!1ePJ!,Xj,!'GLZ8K!tU$!#7N'!'GL02D!,Xj3!s9%3SBa!ty$!3C532E!sF&b!sF$!3C5?2!'GL+2@!#7Y,p+02!$sy%SB!3CL?B!3CL42F!tO&!3CL&!,XtL2C!#7Y,p+02!#X%%SB!+qq?Be!#Gv6!,X~;!#:<->p+02=O3SBfO3SBg!#7N4BQBf!#7N/BO2SB!%]W%2!'7i$SBi!#7NU!-n,%Bj!s3$p!#[7$!yWN!#7NWIO2SBk!t@Y!#7N1!vZ%Q1|QB[Q!#:HQ!#:;,`!#7N|^!t3Y!#7N$X!#7NOXQBgO4SB!&^Z~!&^Z~!&^ZgBl!#7NBKQBgO2SB!1ao?Bm!#Gv3!'J}7Bd!#7NJ!,[p+!'J}Z8[!tU$!#7N'!'J}02H!,[p3!s9%3SBn!ty$n!#7N3I!sF&o!sF$o!#7N?!#4k,!'J}+2@p+02!%#v%SBp!vq@p!#7N4J!tO&q!#7N&!,[zK2!'K$+2Cp+02!'K$&B!'i#?Br!#Gv6!,\+;!#:<-Bp+02AO3SBsO3SB!-9i42FQBs!#7N/FO2SB!-9d%2!,$s$SB!-9dU2!'KD%Bw!s3$p!#[,$!yWN!#7NWMO2SBx!t@Y!#7N1!vZ%Q1|QBhQ!#:HQ!#:;+1d!#7N|k!t3Y!#7N$\!#7NOhQBtO4SB!$2,~!$2,~!$2,gB!2`rC[QBtO2SB!$2,?B!$2,4!'K,7Bq!#7NJ!,^v+!'K,Z!,^v$!'K,'2!'K,02L!,^v4!s9$3SB{!ty$!$2,4M!sF&|!sF$!$2,@!'K,+2!'K,+2Dp+02!'K,&B!$2,?B!$2,5N!tO&!$2,&!,_$M!'K,+2Gp+02!'K,&C!$2,?C!$2,68w!#7N<p+02EO3SC1!#7>5!sC$Q1|QBuQ!#6~Q!#6q+1h!#4+|x!t3Y!#4+$`!#4&M!t7$JO1QC1O4SC!'he~!'he~!'hegC!'heB!,b<-JQC1O3SC!zy$!%U>?C!%U>32!'H#7B!$-cJ!,b7,!'H#Z!,b7$!'H#'2!'H#'!,b7?PQ!ue%!/M{?C!/M{%!uAG!z]$!,b7;!2iz1!s6%2e!,bM-O4!,b[~!,b[25XO2SC6!,b[GC6!,b[nW!,b[1!~fC!,b[~!,b[~!,b[~!,b[~!,b[~!,b[~!,b[~!,b[~!,b[~!,b[~!,b[~!,b[~!,b[Mf2H!#4X$!24j$!,b[$_i2g3Hle!s3$g!s+$!,bz$!,bt&=m!#;e$!7K%$b!,bts!s~&!s+$!,bth=fO!,Ux;!2YQ+=h!#F[$!%i<?C7!#F['!,b~+=d!,b~2=f!,b~1!,fA~!,fAp=a!vK=>Q=]O2SC!'~H?C8!vA7`!vA4a!,fA2i2h2dd!s2$hi2i2x!{[%i!uC$2!2fi&!u?$21!2fi,;i2j2!7HE%j!sS>f!,YO&!s+%2i2k1!t=%k!s+$3o").
Qed.

Lemma dec_plan_ok : forall d, Forall (fun b => 0 <= b < 256) d ->
  Forall op_ok (p_ops (dec_plan d)) /\ (length (p_ops (dec_plan d)) <= 2)%nat.
Proof.
  intros d Hd. unfold dec_plan.
  assert (H1 : Forall (fun b => 0 <= b < 256) (snd (dec_mode d))).
  { destruct d as [|b d']; [constructor| inversion Hd; subst; assumption]. }
  revert H1. destruct (dec_mode d) as [mv d1]. intros H1. cbn [snd] in H1.
  unfold dec_op. destruct d1 as [|b d1']; [cbn; split; [constructor| lia]|].
  inversion H1 as [|? ? Hb Hd1']; subst.
  destruct (dec_op_body_ok (b mod 26) d1' (Z.mod_pos_bound b 26 eq_refl) Hd1') as [Ho1 Hr1].
  cbn -[dec_op_body].
  revert Ho1 Hr1. destruct (dec_op_body (b mod 26) d1') as [o1 d2]. intros Ho1 Hr1. cbn [fst snd] in Ho1, Hr1.
  destruct d2 as [|b2 d2']; [cbn; split; [constructor; [exact Ho1| constructor]| lia]|].
  inversion Hr1 as [|? ? Hb2 Hd2']; subst.
  destruct (dec_op_body_ok (b2 mod 26) d2' (Z.mod_pos_bound b2 26 eq_refl) Hd2') as [Ho2 _].
  cbn -[dec_op_body].
  revert Ho2. destruct (dec_op_body (b2 mod 26) d2') as [o2 d3]. intros Ho2. cbn [fst] in Ho2.
  cbn. split; [repeat constructor; assumption| lia].
Qed.

Lemma upto_nul_len : forall l, (length (upto_nul l) <= length l)%nat.
Proof. induction l as [|b r IH]; [cbn; lia|]. cbn [upto_nul]. destruct (b =? 0); cbn [length]; lia. Qed.

Lemma vla_len : forall v, (length (vla_bytes v []) <= Z.to_nat (v_size v - 1) + 1)%nat.
Proof.
  intros v. unfold vla_bytes. cbv zeta. rewrite length_app.
  pose proof (firstn_le_length (Z.to_nat (v_size v - 1)) (v_copy v ++ [] ++ repeat 0 (Z.to_nat (v_size v - 1)))).
  destruct (1 <=? v_size v); cbn [length]; lia.
Qed.

(** A cell of at least one byte is [v_size] bytes long. *)
Lemma vla_len_eq : forall v, 1 <= v_size v -> length (vla_bytes v []) = Z.to_nat (v_size v).
Proof.
  intros v H. unfold vla_bytes. cbv zeta. rewrite length_app.
  replace (1 <=? v_size v) with true by (symmetry; apply Z.leb_le; lia). cbn [length].
  rewrite firstn_length_le; [lia|]. rewrite !length_app, repeat_length. lia.
Qed.

Definition pf80 (vsnprintf : list Z -> list gz_arg -> option (list Z)) : Prop :=
  (forall v out, in_int v -> vsnprintf FMT_D [GaInt v] = Some out -> zlen out <= 80)
  /\ (forall b out, 0 <= b < 2 ^ 32 -> vsnprintf FMT_F [GaDouble (f32_to_f64 b)] = Some out -> zlen out <= 80)
  /\ (forall c out, 0 <= c < 256 -> vsnprintf FMT_C [GaInt c] = Some out -> zlen out <= 80)
  /\ (forall s out, zlen s <= 16 -> vsnprintf FMT_S [GaStr s] = Some out -> zlen out <= 80)
  /\ (forall s out, zlen s <= 16 -> vsnprintf (upto_nul (no_percent s)) [] = Some out -> zlen out <= 80).

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The sealed mkstemp's open, at forced_only                                 *)
(* ------------------------------------------------------------------------- *)

(** The open itself: fd 3 on the created (or truncated) file, or a forced EISDIR. *)
Lemma h_sys_mkstemp : forall X s0 mode, gs_fds s0 = md_fds0 ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (g_sys_open GZIO_NAME MKSTEMP_FLAGS mode)
    (fun v s mo => own_g X s mo /\
       ((fs_under (gs_fs s0) GZP = false /\ v = 3 /\ s = open_ghost GZP MKF 3 s0)
        \/ (fs_under (gs_fs s0) GZP = true /\ v = - EISDIR /\ s = s0))).
Proof.
  intros X s0 mode Hfds. unfold g_sys_open.
  eapply mspec_fo_bind; [apply mspec_fo_get|]. intros s1.
  apply mspec_fo_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP. fold MKF. rewrite (h_mkf_guard s0 Hfds), h_mkf_node.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_fo_bind with (Q1 := fun v s mo => s = s0 /\
      ((fs_under (gs_fs s0) GZP = false /\ v = 3
        /\ OWN X (Gg (fd_insert md_fds0 (wz 3) (open_entry GZP MKF)) (open_fs (gs_fs s0) GZP MKF)) (gs_p s0) mo)
       \/ (fs_under (gs_fs s0) GZP = true /\ v = - EISDIR /\ own_g X s mo))).
  - apply mspec_fo_sys. intros s mo [-> ->].
    assert (Hsafe : nsafe (NOpenF GZP MKF) mo2).
    { destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
      cbn [nsafe]. split; [rewrite h_mkf; lia|]. split; [reflexivity|].
      split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|]. split; [exact Hl2|]. split; assumption. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst. pose proof Hst as Hst0.
    apply nstep_fo_openf in Hst. unfold wcreate_res_fo in Hst. cbv beta zeta in Hst.
    change (Z.ldiff MKF open_ignored_flags) with wr_create_flags in Hst.
    rewrite wcf_wr_ea, wcf_wr_a, wcf_xc_wr in Hst. cbv iota in Hst. rewrite EFS in Hst.
    destruct (fs_under (gs_fs s0) GZP) eqn:U; cbv iota in Hst.
    + injection Hst as E1 E2 E3. subst rsp mo' evs. exists (- EISDIR). split.
      * unfold dec_open_g. rewrite h_dec_err by (unfold EISDIR; lia). reflexivity.
      * split; [reflexivity|]. right. split; [reflexivity| split; [reflexivity| exact Ho]].
    + unfold create_res_fo in Hst. cbv zeta in Hst. rewrite EF, Hfds, h_alloc0, h_lookup0 in Hst. cbv iota in Hst.
      injection Hst as E1 E2 E3. subst rsp mo' evs. exists 3. split.
      * unfold dec_open_g. rewrite h_dec_val3. rewrite Hfds, h_alloc0, h_lookup0, h_mkf_okb, U. reflexivity.
      * split; [reflexivity|]. left. split; [reflexivity| split; [reflexivity|]].
        eapply own_g_node; [exact Ho| exact (nstep_fo_sub _ _ _ _ _ Hst0)| exact Hsafe| reflexivity| reflexivity|
                            reflexivity].
  - intros v. apply mspec_fo_pointwise. intros s mo [Es H].
    destruct H as [(U & -> & H) | (U & -> & H)].
    + replace (0 <=? 3) with true by reflexivity.
      eapply mspec_fo_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = open_ghost GZP MKF 3 s0).
      * apply mspec_fo_upd'. intros s' mo' [-> ->]. rewrite Es. split; [| reflexivity].
        unfold own_g, open_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. rewrite Hfds. exact H.
      * intros u. apply mspec_fo_ret. intros s' mo' [H' E']. split; [exact H'| left; auto].
    + replace (0 <=? - EISDIR) with false by reflexivity.
      apply mspec_fo_ret. intros s' mo' [-> ->]. split; [exact H| right; auto].
Qed.

(* ------------------------------------------------------------------------- *)
(* close                                                                     *)
(* ------------------------------------------------------------------------- *)

(** close of a fd in the table answers 0 and removes it. *)
Lemma h_close_in : forall X fd e s0, fd_rangeb fd = true -> fd_lookup (gs_fds s0) (wz fd) = Some e ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_close fd)
        (fun r s mo => own_g X s mo /\ r = 0 /\ s = close_ghost fd s0).
Proof.
  intros X fd e s0 Hr Hl. unfold g_sys_close. cbv zeta.
  assert (Hn : (fd =? -1) = false).
  { apply Z.eqb_neq. unfold fd_rangeb in Hr. apply andb_true_iff in Hr as [H1 _]. apply Z.leb_le in H1. lia. }
  rewrite Hn, Hr. cbn [orb].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v = 0
                                  /\ OWN X (Gg (fd_remove (gs_fds s0) (wz fd)) (gs_fs s0)) (gs_p s0) mo).
  - apply mspec_sys. intros s mo [-> Ho]. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    pose proof Hst as Hst0. destruct Hst as (_ & _ & H). rewrite EF, Hl in H. destruct H as [-> ->].
    exists 0. split; [exact h_dec_val0|]. split; [reflexivity|]. split; [reflexivity|].
    eapply own_g_node; [exact Ho| exact Hst0| exact I| reflexivity| |].
    + cbn [m_fds with_fds]. reflexivity.
    + cbn [m_fs with_fds]. exact EFS.
  - intros v. apply mspec_pointwise. intros s mo (Es & -> & H).
    replace (0 =? 0) with true by reflexivity.
    eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = close_ghost fd s0).
    + apply mspec_upd'. intros s' mo' [-> ->]. rewrite Es. split; [| reflexivity].
      unfold own_g, close_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
    + intros u. apply mspec_ret. intros s' mo' [H' E']. split; [exact H'| split; [reflexivity| exact E']].
Qed.

(* ------------------------------------------------------------------------- *)
(* unlinkat, at forced_only                                                  *)
(* ------------------------------------------------------------------------- *)

(** unlinkat(name, 0) with no fd on the name and no key under it: the file removed or -ENOENT. *)
Lemma h_unlink0 : forall X s0, fd_names_path (gs_fds s0) GZP = false -> fs_under (gs_fs s0) GZP = false ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkat GZIO_NAME 0)
    (fun v s mo => own_g X s mo
       /\ ((fs_under (gs_fs s0) GZP = true /\ v = - EISDIR_N /\ s = s0)
           \/ (fs_under (gs_fs s0) GZP = false /\ v <> - EISDIR_N
               /\ (s = s0 \/ s = set_ghost (gs_fds s0) (fs_remove (gs_fs s0) GZP) s0)))).
Proof.
  intros X s0 Hn Hu. unfold g_unlinkat.
  eapply mspec_fo_bind; [apply mspec_fo_get|]. intros s1.
  apply mspec_fo_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP.
  replace (0 =? AT_REMOVEDIR) with false by reflexivity.
  replace (unlink_guard s0 GZP false) with false by (unfold unlink_guard; rewrite Hu, Hn; reflexivity).
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_fo_bind with (Q1 := fun v s mo => s = s0 /\
      ((fs_under (gs_fs s0) GZP = true /\ v = - EISDIR_N /\ own_g X s mo)
       \/ (fs_under (gs_fs s0) GZP = false /\ v <> - EISDIR_N
           /\ ((v <> 0 /\ own_g X s mo)
               \/ (v = 0 /\ OWN X (Gg (gs_fds s0) (fs_remove (gs_fs s0) GZP)) (gs_p s0) mo))))).
  - apply mspec_fo_sys. intros s mo [-> ->].
    destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
    assert (Hsafe : nsafe (NUnlinkat GZP false) mo2).
    { cbn [nsafe]. split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|].
      split; [exact Hl2|]. split; [exact Hsl|]. split; [exact Hdr|].
      split; [rewrite EFS; exact Hu|]. rewrite EF. exact Hn. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst. pose proof Hst as Hst0.
    apply nstep_fo_unlinkat in Hst. unfold unlink_res_fo in Hst. cbv beta zeta in Hst. rewrite EFS, Hu in Hst.
    cbv iota in Hst.
    destruct (fs_lookup (gs_fs s0) GZP) as [d|] eqn:L; cbv iota in Hst.
    + rewrite EF, Hn in Hst. cbv iota in Hst. injection Hst as E1 E2 E3. subst rsp mo' evs.
      exists 0. split; [exact h_dec_val0|]. split; [reflexivity|]. right. split; [exact Hu|].
      split; [unfold EISDIR_N; lia|]. right. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact (nstep_fo_sub _ _ _ _ _ Hst0)| exact Hsafe| reflexivity| |].
      * cbn [m_fds with_fs]. exact EF.
      * cbn [m_fs with_fs]. reflexivity.
    + injection Hst as E1 E2 E3. subst rsp mo' evs. exists (- ENOENT).
      split; [apply h_dec_err; unfold ENOENT; lia|]. split; [reflexivity|]. right. split; [exact Hu|].
      split; [unfold ENOENT, EISDIR_N; lia|]. left. split; [unfold ENOENT; lia| exact Ho].
  - intros v. apply mspec_fo_pointwise. intros s mo [Es H].
    destruct H as [(U & -> & H) | (U & Hv & [(Hv0 & H) | (-> & H)])].
    + replace (- EISDIR_N =? 0) with false by reflexivity. apply mspec_fo_ret. intros s' mo' [-> ->].
      split; [exact H|]. left. split; [exact U|]. split; [reflexivity| exact Es].
    + replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv0). apply mspec_fo_ret.
      intros s' mo' [-> ->]. split; [exact H|]. right. split; [exact U|]. split; [exact Hv| left; exact Es].
    + replace (0 =? 0) with true by reflexivity.
      eapply mspec_fo_bind with
        (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = set_ghost (gs_fds s0) (fs_remove (gs_fs s0) GZP) s0).
      * apply mspec_fo_upd'. intros s' mo' [-> ->]. rewrite Es. split; [|reflexivity].
        unfold own_g, set_ghost. cbn [gs_p gs_fds gs_fs]. exact H.
      * intros u. apply mspec_fo_ret. intros s' mo' [H' E']. split; [exact H'|]. right.
        split; [exact U|]. split; [exact Hv| right; exact E'].
Qed.

Lemma h_rmdir : forall X s0, gs_fds s0 = md_fds0 ->
  fs_under (gs_fs s0) GZP = false ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkat GZIO_NAME AT_REMOVEDIR)
           (fun _ s mo => own_g X s mo /\ s = s0).
Proof.
  intros X s0 Hfds Hu. unfold g_unlinkat.
  eapply mspec_fo_bind; [apply mspec_fo_get|]. intros s1.
  apply mspec_fo_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP.
  replace (AT_REMOVEDIR =? AT_REMOVEDIR) with true by reflexivity.
  replace (unlink_guard s0 GZP true) with false
    by (unfold unlink_guard; rewrite Hfds, Hu, h_hasfile0; reflexivity).
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_fo_bind with (Q1 := fun v s mo => s = s0 /\ v <> 0 /\ own_g X s mo).
  - apply mspec_fo_sys. intros s mo [-> ->].
    destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
    assert (Hsafe : nsafe (NUnlinkat GZP true) mo2).
    { cbn [nsafe]. split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|].
      split; [exact Hl2|]. split; [exact Hsl|]. split; [exact Hdr|].
      split; [rewrite EFS; exact Hu| exact I]. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst.
    apply nstep_fo_unlinkat in Hst. unfold unlink_res_fo in Hst. cbv beta zeta in Hst. rewrite EFS, Hu in Hst.
    cbv iota in Hst.
    destruct (fs_lookup (gs_fs s0) GZP) as [d|]; cbv iota in Hst; injection Hst as E1 E2 E3; subst rsp mo' evs.
    + exists (- ENOTDIR). split; [apply h_dec_err; unfold ENOTDIR; lia|].
      split; [reflexivity|]. split; [unfold ENOTDIR; lia| exact Ho].
    + exists (- ENOENT). split; [apply h_dec_err; unfold ENOENT; lia|].
      split; [reflexivity|]. split; [unfold ENOENT; lia| exact Ho].
  - intros v. apply mspec_fo_pointwise. intros s mo (Es & Hv & H).
    replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv).
    apply mspec_fo_ret. intros s' mo' [-> ->]. split; [exact H| exact Es].
Qed.

(** The driver's malloc at a fixed ghost. *)
Lemma h_malloc_k : forall X n F FS, 0 <= n ->
  mspec (own_k X F FS) (g_malloc n)
        (fun r s mo => match r with Some p => own_k (fst p :: X) F FS s mo | None => own_k X F FS s mo end).
Proof.
  intros X n F FS Hn. unfold g_malloc. eapply mspec_bind; [exact (g_raw_malloc_spec_k X n F FS Hn)|].
  intros [b|]; cbn beta iota.
  - unfold pick_z. eapply mspec_bind with (Q1 := fun _ s mo => own_k (b :: X) F FS s mo).
    + eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [[H _] _]. exact H.
    + intros a. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

End WithCeiling.

(* ------------------------------------------------------------------------- *)
(* The harness                                                               *)
(* ------------------------------------------------------------------------- *)

Section Harn.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
(** The adapter's line on stdout. *)
Variable out : list Z -> Monad.M GSt unit.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).

(** The gz API's rows. *)
Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
(** One row of [ROWS] ([r_putc] .. [r_close]). *)
Local Notation R f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel ROWS).
(** The harness's gzprintf texts are at most 80 bytes (gzprintf_s's premise). *)
Hypothesis PF80 : pf80 vsnprintf.
(** The adapter's line keeps the model side's assertion and the ghost. *)
Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (out l) (fun _ => own_k X F FS).
(** The write cap. *)
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.

Definition CAPV : Z := OB + 3 * WMAX.

(* ------------------------------------------------------------------------- *)
(* The steps on gzops / hzops                                                *)
(* ------------------------------------------------------------------------- *)

Lemma fo_gbind : forall {A B} (m : Monad.M GSt A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q1 Q,
  mspec_fo P m Q1 -> (forall a, mspec_fo (Q1 a) (f a) Q) -> mspec_fo P (gbind gops m f) Q.
Proof. intros A B m f P Q1 Q H1 H2. exact (mspec_fo_bind m f P Q1 Q H1 H2). Qed.

Lemma fo_gret : forall {A} (a : A) (P : @assn GSt) (Q : A -> @assn GSt),
  (forall s mo, P s mo -> Q a s mo) -> mspec_fo P (gret gops a) Q.
Proof. intros A a P Q H. exact (mspec_fo_ret a P Q H). Qed.

Lemma fo_cell : forall (P : @assn GSt) i, mspec_fo P (h_vla_open hops i) (fun _ => P).
Proof.
  intros P i. apply mspec_fo_of. change (h_vla_open hops i) with (g_vla_open i). unfold g_vla_open.
  destruct i as [v|v|sz].
  - eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H _]. exact H.
  - apply mspec_ret. auto.
  - eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H _]. exact H.
Qed.

Lemma fo_cell_copy : forall (P : @assn GSt) v,
  mspec_fo P (h_vla_open hops (VCopy v)) (fun J s mo => P s mo /\ length J = length (vla_bytes v [])).
Proof.
  intros P v. apply mspec_fo_of. change (h_vla_open hops (VCopy v)) with (g_vla_open (VCopy v)).
  unfold g_vla_open.
  eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H HL].
  split; [exact H|]. rewrite Nat2Z.id in HL. destruct (cell_okb v J); [exact HL| reflexivity].
Qed.

Lemma fo_cell_zero : forall (P : @assn GSt) v,
  mspec_fo P (h_vla_open hops (VZero v)) (fun J s mo => P s mo /\ J = vla_bytes v []).
Proof.
  intros P v. apply mspec_fo_of. change (h_vla_open hops (VZero v)) with (g_vla_open (VZero v)).
  unfold g_vla_open. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
Qed.

Lemma fo_close : forall (P : @assn GSt), mspec_fo P (h_vla_close hops) (fun _ => P).
Proof. intros P. exact (mspec_fo_ret tt P (fun _ => P) (fun s mo H => H)). Qed.

(** The sealed mkstemp through musl's open. *)
Lemma h_c_mkstemp : forall X s0, gs_fds s0 = md_fds0 ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    (fun r s mo => own_g X s mo /\
       ((fs_under (gs_fs s0) GZP = false /\ r = inl 3 /\ s = open_ghost GZP MKF 3 s0)
        \/ (fs_under (gs_fs s0) GZP = true /\ (exists e, r = inr e) /\ s = s0))).
Proof.
  intros X s0 Hfds. unfold c_open.
  eapply fo_gbind; [exact (h_sys_mkstemp X s0 _ Hfds)|]. intros v. cbv beta.
  apply mspec_fo_pointwise. intros s mo (Ho & H).
  replace ((0 <=? v) && negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false
    by (destruct (0 <=? v); reflexivity).
  eapply fo_gbind with (Q1 := fun _ s' mo' => s' = s /\ mo' = mo); [apply fo_gret; intros s1 mo1 H1; exact H1|].
  intros u.
  apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho|].
  destruct H as [(U & -> & ->)|(U & -> & ->)].
  - left. split; [exact U| split; reflexivity].
  - right. split; [exact U| split; [eexists; reflexivity| reflexivity]].
Qed.

Lemma h_c_close3 : forall X e s0, fd_lookup (gs_fds s0) (wz 3) = Some e ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (c_close gops 3) (fun _ s mo => own_g X s mo /\ s = close_ghost 3 s0).
Proof.
  intros X e s0 Hl. unfold c_close.
  eapply fo_gbind; [apply mspec_fo_of; exact (h_close_in X 3 e s0 eq_refl Hl)|].
  intros r. cbv beta zeta. apply mspec_fo_pointwise. intros s mo (Ho & -> & ->).
  apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho| reflexivity].
Qed.

Lemma h_c_close_neg : forall X s0, gs_fds s0 = md_fds0 ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (c_close gops (-1))
           (fun _ s mo => own_g X s mo /\ gs_fds s = md_fds0 /\ gs_fs s = gs_fs s0).
Proof.
  intros X s0 Hfds. unfold c_close.
  eapply fo_gbind; [apply mspec_fo_of; exact (g_sys_close_spec_s X (-1) s0 (or_introl eq_refl))|].
  intros r. cbv beta zeta. apply mspec_fo_pointwise. intros s mo (Ho & [(_ & ->)|(_ & ->)]).
  - apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho|]. unfold close_ghost. cbn [gs_fds gs_fs set_ghost].
    rewrite Hfds. split; [exact h_rem_neg| reflexivity].
  - apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho| split; [exact Hfds| reflexivity]].
Qed.

(** Between calls: lps's starting table, a file system keeping both premises. *)
Definition hinv (Y : list bptr) : @assn GSt := fun s mo => own_g Y s mo /\ gs_fds s = md_fds0 /\ gz_fs_ok (gs_fs s).

(** musl's remove of the temp file, where no key lives under the name. *)
Lemma h_remove : forall X s0, gs_fds s0 = md_fds0 -> fs_under (gs_fs s0) GZP = false ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (remove_path gops hops GZIO_NAME) (fun _ => hinv X).
Proof.
  intros X s0 Hfds Hu. unfold remove_path.
  eapply fo_gbind; [exact (h_unlink0 X s0 ltac:(rewrite Hfds; reflexivity) Hu)|]. intros r. cbv beta.
  apply mspec_fo_pointwise. intros s mo (Ho & [(U & -> & ->)|(U & Hr & Es)]).
  - rewrite Hu in U. discriminate U.
  - replace (r =? - EISDIR_N) with false by (symmetry; apply Z.eqb_neq; exact Hr).
    apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho|].
    destruct Es as [->| ->]; cbn [gs_fds gs_fs set_ghost].
    + split; [exact Hfds| apply fsok_of_notunder; exact Hu].
    + split; [exact Hfds|]. apply fsok_of_notunder. rewrite h_under_remove. exact U.
Qed.

(* ------------------------------------------------------------------------- *)
(* Within a call                                                             *)
(* ------------------------------------------------------------------------- *)

Definition hci (Y : list bptr) (i : Z) (f : option G) : @assn GSt := fun s mo =>
  h_own Y CAPV f s mo /\
  match f with
  | None => gs_fds s = md_fds0 /\ fs_under (gs_fs s) GZP = false
  | Some g => g_fd g = 3 /\ fd_on s 3 GZP /\ (exists e, gs_fds s = fd_insert md_fds0 (wz 3) e)
              /\ fs_under (gs_fs s) GZP = false /\ gz_used g <= i * KMAX /\ - i <= x_pos (g_x g)
              /\ (g_mode g = GZ_WRITE -> flen s 3 + obound g <= OB + i * WMAX)
  end.

Lemma hci_mono : forall Y i j f s mo, 0 <= i <= j -> hci Y i f s mo -> hci Y j f s mo.
Proof.
  intros Y i j f s mo Hij [Ho Hc]. split; [exact Ho|]. destruct f as [g|]; [|exact Hc].
  destruct Hc as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
  assert (i * WMAX <= j * WMAX) by (apply Z.mul_le_mono_nonneg_r; lia).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [unfold KMAX in *; lia|]. split; [lia|]. intros Hw. specialize (H7 Hw). lia.
Qed.

(** One API row, from [hci] after [i] operations to [hci] after [i + 1]. *)
Lemma hci_api : forall {A} k (hd : option G -> A -> option G) m Y i f,
  api_s dblocks iblocks dsinv obound wcost k hd m -> 0 <= k <= KMAX -> 0 <= i <= 1 ->
  mspec_fo (hci Y i f) (m f) (fun r => hci Y (i + 1) (hd f r)).
Proof.
  intros A k hd m Y i f Hrow Hk Hi.
  apply mspec_fo_pointwise. intros s0 mo0 [Ho Hc].
  assert (Hiw : i * WMAX <= WMAX) by nia.
  eapply mspec_fo_conseq.
  - apply mspec_fo_of. apply (Hrow Y CAPV f GZP s0).
    + intros g ->. destruct Hc as (_ & _ & _ & _ & Hu & _). unfold gz_used in Hu. unfold POS_MAX, KMAX in *. lia.
    + intros g ->. destruct Hc as (_ & _ & _ & _ & _ & Hx & _). unfold POS_MAX. lia.
    + intros g ->. destruct Hc as (Hfd & Hon & _). rewrite Hfd. exact Hon.
    + intros g -> Hw. destruct Hc as (Hfd & _ & _ & _ & _ & _ & Hfl). rewrite Hfd. specialize (Hfl Hw).
      pose proof (WC k Hk). unfold CAPV. lia.
  - intros s mo [-> ->]. split; [reflexivity| exact Ho].
  - intros r s mo (Ho' & Hstep & Hgrow & Hmove & Hnull). split; [exact Ho'|].
    destruct f as [g|].
    + destruct Hc as (Hfd & Hon & (e0 & Ef0) & Hu0 & Hused & Hx & Hfl).
      destruct (hd (Some g) r) as [g'|] eqn:Ehd.
      * destruct (proj2 Hstep g g' eq_refl ltac:(first [exact Ehd | reflexivity])) as (Hm & Hfd' & Hused' & Hx').
        destruct (Hmove g eq_refl) as [HF HS]. rewrite Hfd in HF.
        split; [rewrite Hfd', Hfd; reflexivity|].
        assert (Htab : (exists e, gs_fds s = fd_insert md_fds0 (wz 3) e) /\ fd_on s 3 GZP).
        { destruct HF as [(e & He & EF)|EF].
          - split; [exists e; rewrite EF, Ef0; apply md_insert_insert|].
            exists e. split; [unfold gfd; rewrite EF; apply md_lookup_insert_same| exact He].
          - split; [exists e0; rewrite EF; exact Ef0|]. unfold fd_on, gfd in *. rewrite EF. exact Hon. }
        destruct Htab as [Htab Hon']. split; [exact Hon'|]. split; [exact Htab|].
        split; [destruct HS as [ES|(d & ES)]; rewrite ES; [exact Hu0| rewrite h_under_set; exact Hu0]|].
        split; [unfold KMAX in *; lia|]. split; [lia|].
        intros Hw. rewrite Hm in Hw.
        pose proof (Hgrow g g' eq_refl ltac:(first [exact Ehd | reflexivity]) Hw) as Hg.
        rewrite Hfd', Hfd in Hg. specialize (Hfl Hw). pose proof (WC k Hk). lia.
      * exfalso. pose proof (proj1 Hstep ltac:(first [exact Ehd | reflexivity])) as E. discriminate E.
    + destruct (Hnull eq_refl) as (Ehd & EF & ES). rewrite Ehd. destruct Hc as [Hf0 Hfs0].
      split; [rewrite EF; exact Hf0| rewrite ES; exact Hfs0].
Qed.

(** gzclose from [hci]: the table back at [md_fds0], the name no directory. *)
Lemma hci_close : forall Y i f, 0 <= i <= 2 ->
  mspec_fo (hci Y i f) (gzclose gops gfuel f)
           (fun _ s mo => own_g Y s mo /\ gs_fds s = md_fds0 /\ fs_under (gs_fs s) GZP = false).
Proof.
  intros Y i f Hi. apply mspec_fo_pointwise. intros s0 mo0 [Ho Hc].
  assert (Hiw : i * WMAX <= 2 * WMAX) by nia.
  eapply mspec_fo_conseq.
  - apply mspec_fo_of. apply (R r_close Y CAPV f GZP s0).
    + intros g ->. destruct Hc as (_ & _ & _ & _ & Hu & _). unfold gz_used in Hu. unfold POS_MAX, KMAX in *. lia.
    + intros g ->. destruct Hc as (Hfd & Hon & _). rewrite Hfd. exact Hon.
    + intros g -> Hw. destruct Hc as (Hfd & _ & _ & _ & _ & _ & Hfl). rewrite Hfd. specialize (Hfl Hw).
      pose proof (WC 0 ltac:(unfold KMAX; lia)). unfold CAPV. lia.
  - intros s mo [-> ->]. split; [reflexivity| exact Ho].
  - intros r s mo (Ho' & Hsome & Hnone). split; [exact Ho'|].
    destruct f as [g|].
    + destruct Hc as (Hfd & _ & (e0 & Ef0) & Hu0 & _). destruct (Hsome g eq_refl) as [EF ES].
      rewrite Hfd, Ef0 in EF. rewrite md_remove_insert in EF by exact h_lookup0. split; [exact EF|].
      destruct ES as [ES|(d & ES)]; rewrite ES; [exact Hu0| rewrite h_under_set; exact Hu0].
    + destruct Hc as [Hf0 Hfs0]. destruct (Hnone eq_refl) as [EF ES]. rewrite EF, ES. split; assumption.
Qed.

(** One decoded operation. *)
Lemma h_run_op : forall Y i f o, op_ok o -> 0 <= i <= 1 ->
  mspec_fo (hci Y i f) (run_op gops hops gfuel f o) (fun r => hci Y (i + 1) (fst r)).
Proof.
  intros Y i f o Ho Hi. unfold run_op. cbv beta zeta.
  pose proof PF80 as (PFD & PFF & PFC & PFS & PFT).
  destruct o; cbn [op_ok] in Ho.
  - (* GPutc *)
    eapply fo_gbind; [apply (hci_api 1 hd1 _ Y i f (R r_putc _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPuts *)
    eapply fo_gbind; [apply fo_cell_copy|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ.
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_puts _)); [| exact Hi]|].
    { unfold zlen, KMAX. pose proof (upto_nul_len J).
      match goal with H : v_size ?v <= 16 |- _ => pose proof (vla_len v) end. lia. }
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GFwrite *)
    eapply fo_gbind; [apply fo_cell_copy|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ.
    destruct Ho as (Hsz & Hn & Hv).
    assert (Hb : sz * nitems <= zlen J) by (unfold zlen; rewrite HJ, vla_len_eq by nia; lia).
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_fwrite J sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GRead *)
    eapply fo_gbind; [apply fo_cell|]. intros J. cbn beta.
    eapply fo_gbind; [apply (hci_api _ hd2 _ Y i f (R r_read sz ltac:(lia))); [unfold KMAX; lia| exact Hi]|].
    intros [[f' r'] x]. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GSeek *)
    assert (Hp : forall x, x <= 256 -> x <= POS_MAX) by (intros x Hx; unfold POS_MAX; lia).
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_seek _ _ (Hp _ Ho))); [unfold KMAX; lia| exact Hi]|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GTell *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GGetc *)
    eapply fo_gbind; [apply (hci_api 1 hd1 _ Y i f (R r_getc)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GUngetc *)
    eapply fo_gbind; [apply (hci_api 1 hd1 _ Y i f (R r_ungetc _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GGets *)
    eapply fo_gbind; [apply fo_cell|]. intros J. cbn beta.
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_gets sz ltac:(lia))); [unfold KMAX; lia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GSetparams *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_setparams _ _ (proj1 Ho) (proj2 Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GFlush *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_flush _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfD *)
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFD value o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfF *)
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFF bits o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfC *)
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFC c o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfS *)
    eapply fo_gbind; [apply fo_cell_copy|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ.
    assert (HJ16 : zlen (upto_nul J) <= 16) by (unfold zlen; pose proof (upto_nul_len J); pose proof (vla_len v); lia).
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFS _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfFmt *)
    eapply fo_gbind; [apply fo_cell_zero|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ.
    assert (HJ16 : zlen J <= 16) by (subst J; unfold zlen; pose proof (vla_len v); lia).
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFT _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GOffset *)
    eapply fo_gbind; [apply (hci_api 0 hd0 _ Y i f (R r_offset)); unfold KMAX; lia|].
    intros x. cbn beta. apply fo_gret. intros s mo H. exact H.
  - (* GRewind *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_rewind)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GEof *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GDirect *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_direct)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GBuffer *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_buffer _ Ho)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GError *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GClearerr *)
    eapply fo_gbind; [apply (hci_api 0 hdi _ Y i f (R r_clearerr)); unfold KMAX; lia|].
    intros f'. cbn beta. apply fo_gret. intros s mo H. exact H.
  - (* GFread *)
    eapply fo_gbind; [apply fo_cell|]. intros J. cbn beta.
    eapply fo_gbind; [apply (hci_api _ hd2 _ Y i f (R r_fread sz nitems ltac:(lia) ltac:(lia) ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [[f' r'] x]. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GGetc_ *)
    eapply fo_gbind; [apply (hci_api 1 hd1 _ Y i f (R r_getc)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GClose *)
    eapply fo_gbind; [apply (hci_close Y i f); lia|]. intros [r1 r2]. cbn beta iota.
    apply fo_gret. intros s mo (Ho' & Hf & Hfs). split; [apply h_own_None; exact Ho'| split; assumption].
  - (* GVersion *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GCompileFlags *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GCrcTable *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GZError *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
Qed.

Lemma h_run_ops : forall Y os i f, Forall op_ok os -> 0 <= i -> i + Z.of_nat (length os) <= 2 ->
  mspec_fo (hci Y i f) (run_ops gops hops gfuel f os) (fun r => hci Y 2 (fst r)).
Proof.
  intros Y os. induction os as [|o os IH]; intros i f Hok Hi Hl; cbn [run_ops].
  - apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. cbn [length Z.of_nat] in Hl. lia.
  - inversion Hok as [|? ? Ho Hos]; subst. cbn [length] in Hl. rewrite Nat2Z.inj_succ in Hl.
    eapply fo_gbind; [apply h_run_op; [exact Ho| lia]|]. intros [f' stop]. cbn beta iota.
    destruct stop.
    + apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
    + apply (IH (i + 1) f' Hos); lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* One call, the calls, the adapter                                          *)
(* ------------------------------------------------------------------------- *)


Lemma h_out : forall Y rc, rc = 0 \/ rc = -1 -> mspec_fo (hinv Y) (h_stdout hops (dec_line rc)) (fun _ => hinv Y).
Proof.
  intros Y rc Hrc. apply mspec_fo_pointwise. intros s mo (Ho & Hf & Hfs).
  eapply mspec_fo_conseq;
    [apply (OUT Y (gs_fds s) (gs_fs s) (dec_line rc)); destruct Hrc as [->| ->]; [left| right]; reflexivity| |].
  - intros s' mo' [-> ->]. split; [exact Ho| split; reflexivity].
  - intros _ s' mo' [Ho' [E1 E2]]. split; [exact Ho'|]. rewrite E1, E2. split; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* The patched harness (GzM/MHarnessP)                                       *)
(* ------------------------------------------------------------------------- *)

(** One operation of the patched harness: [h_run_op]'s steps, with patch 03's zero-filled cells (cases 1, 2,
    11/3).  Every other case is [h_run_op]'s as it is: patch 01's one-byte minimum (cases 3, 8, 19) only resizes a
    cell nobody reads, so those cases are [run_op]'s up to conversion. *)
Lemma h_run_op_p : forall Y i f o, op_ok o -> 0 <= i <= 1 ->
  mspec_fo (hci Y i f) (run_op_p gops hops gfuel f o) (fun r => hci Y (i + 1) (fst r)).
Proof.
  intros Y i f o Ho Hi.
  destruct o; cbn [run_op_p]; try exact (h_run_op Y i f _ Ho Hi); cbv beta zeta; cbn [op_ok] in Ho.
  - (* GPuts *)
    eapply fo_gbind; [apply fo_cell_zero|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ. subst J.
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_puts _)); [| exact Hi]|].
    { unfold zlen, KMAX. pose proof (upto_nul_len (vla_bytes v [])). pose proof (vla_len v). lia. }
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GFwrite *)
    eapply fo_gbind; [apply fo_cell_zero|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ. subst J.
    destruct Ho as (Hsz & Hn & Hv).
    assert (Hb : sz * nitems <= zlen (vla_bytes v [])) by (unfold zlen; rewrite vla_len_eq by nia; lia).
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_fwrite _ sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfS *)
    pose proof PF80 as (_ & _ & _ & PFS & _).
    eapply fo_gbind; [apply fo_cell_zero|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ. subst J.
    assert (HJ16 : zlen (upto_nul (vla_bytes v [])) <= 16)
      by (unfold zlen; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFS _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
Qed.

Lemma h_run_ops_p : forall Y os i f, Forall op_ok os -> 0 <= i -> i + Z.of_nat (length os) <= 2 ->
  mspec_fo (hci Y i f) (run_ops_p gops hops gfuel f os) (fun r => hci Y 2 (fst r)).
Proof.
  intros Y os. induction os as [|o os IH]; intros i f Hok Hi Hl; cbn [run_ops_p].
  - apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. cbn [length Z.of_nat] in Hl. lia.
  - inversion Hok as [|? ? Ho Hos]; subst. cbn [length] in Hl. rewrite Nat2Z.inj_succ in Hl.
    eapply fo_gbind; [apply h_run_op_p; [exact Ho| lia]|]. intros [f' stop]. cbn beta iota.
    destruct stop.
    + apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
    + apply (IH (i + 1) f' Hos); lia.
Qed.

(* here stood the unpatched harness's run lemmas [h_fuzz_one], [h_run_calls], [h_target_run];
   they are gone because on model that run reaches unlinkat of an implied directory, so they are false,
   and no text used them. *)

(** One patched call: [h_fuzz_one]'s proof, the mode cell zero-filled; since patch 05 a failed mkstemp (a forced
    EISDIR here) returns 0 at once, and a created file is closed, then the rest runs from the empty file. *)
Lemma h_fuzz_one_p : forall Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinv Y) (fuzz_one_p gops hops gfuel d) (fun rc s mo => hinv Y s mo /\ (rc = 0 \/ rc = -1)).
Proof.
  intros Y d Hd. destruct (dec_plan_ok d Hd) as [Hops Hlen].
  unfold fuzz_one_p.
  apply mspec_fo_pointwise. intros s0 mo0 (Ho & Hfds & Hfs).
  eapply fo_gbind;
    [eapply mspec_fo_pre; [exact (h_c_mkstemp Y s0 Hfds)| intros s mo [-> ->]; split; [reflexivity| exact Ho]]|].
  intros rfd. apply mspec_fo_pointwise. intros s1 mo1 (Ho1 & [(Um & -> & ->)|(Um & (e & ->) & ->)]); cbv beta iota.
  2: { apply fo_gret. intros s mo [-> ->]. split; [split; [exact Ho1| split; assumption]| left; reflexivity]. }
  (* the call carries "the name no directory" (Um), which the remove needs on *)
  eapply fo_gbind with (Q1 := fun _ s mo => (own_g Y s mo /\ gs_fds s = md_fds0 /\ fs_under (gs_fs s) GZP = false)
                                           /\ (forall dd, fs_lookup (gs_fs s) GZP = Some dd -> dd = [])).
  { eapply mspec_fo_conseq;
      [apply (h_c_close3 Y (open_entry GZP MKF) (open_ghost GZP MKF 3 s0));
       unfold open_ghost; cbn [gs_fds set_ghost]; rewrite Hfds; reflexivity
      | intros s mo [-> ->]; split; [reflexivity| exact Ho1]|].
    intros _ s mo [Ho2 ->]. split; [split; [exact Ho2| split]|].
    - unfold close_ghost, open_ghost. cbn [gs_fds set_ghost]. rewrite Hfds. apply md_remove_insert.
      exact h_lookup0.
    - unfold close_ghost, open_ghost. cbn [gs_fs set_ghost].
      change (open_fs (gs_fs s0) GZP MKF) with (fs_set (gs_fs s0) GZP []). rewrite h_under_set. exact Um.
    - intros dd. unfold close_ghost, open_ghost. cbn [gs_fs set_ghost].
      change (open_fs (gs_fs s0) GZP MKF) with (fs_set (gs_fs s0) GZP []).
      rewrite h_lookup_set_self. intros E. injection E as <-. reflexivity. }
  intros u. unfold fuzz_rest_p. cbv beta zeta.
  eapply fo_gbind; [apply fo_cell|]. intros m. cbv beta.
  apply mspec_fo_pointwise. intros s2 mo2 ((Ho2 & Hfds2 & Hfs2) & Hemp2).
  assert (Ha : 3 <= bv_unsigned (alloc_fd (gs_fds s2)) <= 4096).
  { rewrite Hfds2, h_alloc0. change (bv_unsigned (wz 3)) with 3. lia. }
  assert (Hob : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= CAPV).
  { intros g Hs Hn Hk. pose proof (OB0 g Hs Hn Hk). unfold CAPV. lia. }
  pose proof (R r_open Y CAPV GZIO_NAME (upto_nul m) s2 h_gzp_ok h_gzn_bytes h_gzn_len Ha
                ltac:(rewrite Hfds2; reflexivity) Hemp2
                (proj1 (fsok_of_notunder _ Hfs2)) Hob CAP) as Hopen.
  eapply fo_gbind;
    [eapply mspec_fo_pre; [exact (mspec_fo_of _ _ _ Hopen)| intros s mo [-> ->]; split; [reflexivity| exact Ho2]]|].
  intros f. cbv beta. apply mspec_fo_pointwise. intros s3 mo3 (Ho3 & Hok & Hfs3 & Hsome & Hnone).
  fold GZP in Hfs3, Hsome.
  assert (Hci : hci Y 0 f s3 mo3).
  { split; [exact Ho3|]. destruct f as [g|].
    - destruct (Hsome g eq_refl) as (Hfd & Hon & (e & Ef) & Hu & Hsz & Hsk & Hfl).
      rewrite Hfds2, h_alloc0 in Hfd, Ef. change (bv_unsigned (wz 3)) with 3 in Hfd.
      destruct Hok as [_ Hok]. destruct (Hok g eq_refl) as [Hused Hx].
      split; [exact Hfd|]. split; [rewrite <- Hfd; exact Hon|]. split; [exists e; exact Ef|].
      split; [destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hu| rewrite h_under_set; exact Hu]|].
      split; [lia|]. split; [lia|].
      intros Hw. pose proof (proj2 Ho3) as Hh. apply h_ok_Some in Hh as (_ & Hwr & _).
      destruct (Hwr Hw) as [[Hfresh _] _]. destruct (Hfresh Hsz) as [Hain _].
      pose proof (OB0 g Hsz Hain Hsk). rewrite Hfd in Hfl. lia.
    - split; [rewrite (Hnone eq_refl); exact Hfds2|].
      destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hfs2| rewrite h_under_set; exact U]. }
  eapply fo_gbind;
    [eapply mspec_fo_pre; [apply (h_run_ops_p Y (p_ops (dec_plan d)) 0 f Hops); lia| intros s mo [-> ->]; exact Hci]|].
  intros [f' stop]. cbv beta iota.
  eapply fo_gbind; [apply (hci_close Y 2 f'); lia|]. intros r. cbv beta.
  apply mspec_fo_pointwise. intros s4 mo4 (Ho4 & Hfds4 & Hfs4).
  eapply fo_gbind;
    [eapply mspec_fo_pre; [exact (h_remove Y s4 Hfds4 Hfs4)| intros s mo [-> ->]; split; [reflexivity| exact Ho4]]|].
  intros r2. cbv beta.
  eapply fo_gbind; [apply fo_close|]. intros u2.
  apply fo_gret. intros s mo H. split; [exact H|]. destruct stop; [right| left]; reflexivity.
Qed.

Lemma h_run_calls_p : forall Y d n bad, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinv Y) (run_calls_p gops hops gfuel d n bad) (fun _ => hinv Y).
Proof.
  intros Y d n. induction n as [|n IH]; intros bad Hd; cbn [run_calls_p].
  - apply fo_gret. auto.
  - eapply fo_gbind; [apply h_fuzz_one_p; exact Hd|]. intros rc. cbv beta.
    apply mspec_fo_pure. intros Hrc.
    eapply fo_gbind; [apply h_out; exact Hrc|]. intros u. apply IH. exact Hd.
Qed.

(** The patched run: [h_target_run]'s proof over [h_run_calls_p]. *)
Lemma h_target_run_p : forall X d cfg FS, gz_fs_ok FS -> Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (target_run_p gops hops gfuel d cfg)
           (fun _ => lownA own_w X).
Proof.
  intros X d cfg FS Hfs Hd. unfold target_run_p. cbv zeta.
  apply mspec_fo_pointwise. intros s0 mo0 [(Y & Ho) [Ef Efs]].
  eapply fo_gbind with (Q1 := fun a s mo => match a with
                                            | None => own_g (Y ++ X) s mo
                                            | Some None => hinv (Y ++ X) s mo
                                            | Some (Some q) => hinv (fst q :: Y ++ X) s mo
                                            end).
  - destruct (zlen d =? 0); cbv iota.
    + apply fo_gret. intros s mo [-> ->]. split; [exact Ho| split; [exact Ef| rewrite Efs; exact Hfs]].
    + eapply fo_gbind.
      { eapply mspec_fo_pre; [apply mspec_fo_of; apply (h_malloc_k (Y ++ X) (zlen d) md_fds0 FS);
                              unfold zlen; lia|].
        intros s mo [-> ->]. split; [exact Ho| split; assumption]. }
      intros [q|]; cbv beta iota; apply fo_gret; intros s mo [H [E1 E2]].
      * split; [exact H| split; [exact E1| rewrite E2; exact Hfs]].
      * exact H.
  - intros [[q|]|]; cbv beta iota.
    + eapply fo_gbind; [apply h_run_calls_p; exact Hd|]. intros bad.
      eapply fo_gbind; [eapply mspec_fo_pre; [apply mspec_fo_of, (g_free_spec (Y ++ X) q)| intros s mo [H _]; exact H]|].
      intros u. apply fo_gret. intros s mo H. exists Y. apply own_g_w. exact H.
    + eapply fo_gbind; [apply h_run_calls_p; exact Hd|]. intros bad.
      eapply fo_gbind; [apply mspec_fo_of, g_free_none_spec|]. intros u.
      apply fo_gret. intros s mo (H & _). exists Y. apply own_g_w. exact H.
    + apply fo_gret. intros s mo H. exists Y. apply own_g_w. exact H.
Qed.

(** MDriver's [Hrun] at the instance, under GzSt's two named premises: GzProg's [run_g], which on the patched tree
 is [target_run_p] ([h_target_run_p]); on the
    issued plain image it was the issued [target_run]. *)
Theorem gz_hrun : forall X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS ->
  Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run_g gops hops gfuel cfg payload)
           (fun _ => lownA own_w X).
Proof. intros X cfg payload FS Hfs Hd. unfold run_g. exact (h_target_run_p X payload [cfg] FS Hfs Hd). Qed.

End Harn.
