(*         (Part D, ZI_SD,           ): the representation plumbing ZI_SD needs between pc-inflate's srep_inf (ZiRepU:
   the J6U state layer IS6, E1 MemRel cells) and the kit DU framework's rw_cells the walks read, both ways:
   - reading: the state's head and window block, the window's bytes, as rw_cells (through Lib/CellBridge);
   - writing back: the state's 32 scalars at a memory that changed only in the fields inflateSetDictionary writes
     (mode, havedict, wsize, whave, wnext, window), and the window's bytes as MemRel cells. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateIeq InflateIeqKit InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RHeapTailU.   (* zlib 1.4: wr_bytes_rd, for the struct's padding bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import H_updwinU H_isdU H_uwrunU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiSetdictKit () := KReplay.lz_vm "##~VI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00C!t/V4D17b3J6U3IS6;is6_scalarsK9!ssU3J6S8ISLayout7is_ptrs01!vW25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3add!y#>Z!xZI1C!u%8not!uB82eq00C!vOWLib3Mem2wa!seW2E16MemRel4cell!xn\2DU5DUImg5psegsK!{O;3nat!v_/!sE71C!{Ms8is_wbits!xF@1!y%=pow!tct7is_mode!t#xlast!t#xwrap!t#t;is_havedict!xkxflags!v-xdmax!u%xcheck!t$xtotal!v'xhead!}sysize!t$yhav!t$znex!}:yhold!t#xbit!|4u9is_length!t%xoffse!#3<xextr!#<DW!#@T/<codeptr_addr!tvt:!v|%c!#9?v;is_dist!t'x!u/&!z1x!u/'!t'x8is_!w6y7is_nlen!u%ydi!#>Qyhav!#H8<3mu!#9bx!#6\{san!xIyba!#=gu6is_was!}Uxreq!#Cuw!t&&bits!#L{74Tru!#QCY!#8}Bet!#HBx=!t%$!#FB{:!t,$!#A<x!t&&!#A>w!t&&nextK!#Tq;1C;!tEU!#Q+&2Zi<ZiSetdictKit:cell!sJ%!#4B;6of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB9and_morph!#UH78iff_refl!smB5mkrelK!#Ur:1!seB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!tzEappI!#Ts?!#Z6<>pow_pos_nonneg!sN<:pow!sJ&!#V-;4list01I!t~5:ZM!u1,!t#$!yo$!#_H-!sr80K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI22!sIE1!tbD3Op203K!vaA!smJ5!sm<!#g:&2!x9<8B!v;&!sH6!{f-CZ!sT$Checker_sou!xn?bool!#j0-!sF81!t@A=!t@0C!{^<4find!y=F3!sJF7!#?175False!{68!xe27K!#?q<1!#e1`6fields!#4tA2!wZ=prod!wZ?!sF$1!#Q`c6q_strm!snd8q_wind!#dbh6ZIface3arr!#K'<leb!sC=eqb!tWg=!#@g%IeqApi6UWnorm!#qHf4Prog1M!#Foh!vM&2SM!stn4sret!#4WC!#k~t;!#Dm$!ybs8arr_blit!#K$v!t}'!zM<subC!~$<negb!u`n6wrap32!|G>tbK!{%n1!|wu3UWK!#J?n7uwk_res".
Open Scope Z_scope.

(* ===================================================================== *)
(** ** cells: read-only and writable *)
(* ===================================================================== *)
Lemma ro_rw : forall m A cs, ro_cells psegs m A cs -> wr_at psegs m A (Z.of_nat (cells_size cs)) -> rw_cells psegs m A cs.
Proof. intros m A cs H W. split; assumption. Qed.

Lemma ro_cells_cons : forall m A c cs, ro_cells psegs m A [c] -> ro_cells psegs m (A + Z.of_nat (csize c)) cs ->
  ro_cells psegs m A (c :: cs).
Proof.
  intros m A c cs [W1 B1] [W2 B2]. split.
  - cbn in W1 |- *. tauto.
  - cbn [cells_bytes] in B1 |- *. rewrite app_nil_r in B1. apply bytes_at_app. split; [exact B1|].
    rewrite cbytes_length by (cbn in W1; tauto). exact B2.
Qed.

Lemma wr_at_sub : forall m A n B k, wr_at psegs m A n -> A <= B -> 0 <= k -> B + k <= A + n -> wr_at psegs m B k.
Proof.
  intros m A n B k (H0 & H1 & H) AB K0 BK. split; [lia|]. split; [lia|].
  intros i Hi. replace (B + i) with (A + (B - A + i)) by lia. apply H. lia.
Qed.

Lemma ro_C8 : forall m a v, MemRel.cell psegs m a 8 v -> 0 <= a -> a + 8 <= 2^64 -> ro_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof. intros. apply CellBridge.cell_ro_cells_C8; assumption. Qed.
Lemma ro_C4 : forall m a v, MemRel.cell psegs m a 4 v -> 0 <= a -> a + 4 <= 2^64 -> ro_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof. intros. apply CellBridge.cell_ro_cells_C4; assumption. Qed.

(** IS6's 32 scalars, field by field *)
Ltac is6_open H :=
  unfold IS6.is6_scalars, IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals, Segs6u.s6u_segs in H;
  cbn [MemRel.fields ISLayout.q_strm ISLayout.q_window] in H.

Ltac fix_addr k := lazymatch goal with |- ro_cells _ _ ?a _ => replace a with k by (cbn [csize]; lia) end.

(** zlib 1.4 (                 ): [n] padding bytes of a writable block outside the image, as one byte cell (the
    representation IS6 names the 34 scalars only; the struct's padding reads as whatever bytes the block holds) *)
Lemma ro_pad : forall m a n, 0 <= n -> wr_at psegs m a n ->
  (a + n <= AddrU.img_lo \/ AddrU.img_hi <= a) ->
  exists bs, ro_cells psegs m a [CB (Z.to_nat n) bs].
Proof.
  intros m a n N0 W OUT.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RHeapTailU.wr_bytes_rd m a n N0 W ltac:(intros i Hi; lia)) as (bs & B & L).
  exists bs. split.
  - cbn. split; [lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
Qed.

(** the state's head as inflateSetDictionary reads it (zlib 1.4: reqwrap at S + 20, IS6's 33rd scalar; 4 padding
    bytes at S + 36; the state outside the image, for the padding's bytes) *)
Lemma isd_cells_of : forall m S pv W s,
  IS6.is6_scalars m S (ISLayout.ISP pv W) s -> 0 <= S -> S + 7176 <= 2^64 -> wr_at psegs m S 7176 ->
  (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
  exists ipad,
    rw_cells psegs m S (isd_cells pv (is_mode s) (is_last s) (is_wrap s) (is_reqwrap s) (is_havedict s) (is_flags s)
                          (is_dmax s) ipad (is_check s)).
Proof.
  intros m S pv W s H S0 SH WR OUT. is6_open H.
  pose proof H as HQ. do 32 (destruct HQ as [_ HQ]). destruct HQ as [CRW _].
  destruct H as (C0 & C8 & C12 & C16 & C20 & C24 & C28 & C32 & _).
  destruct (ro_pad m (S + 36) 4 ltac:(lia) ltac:(eapply wr_at_sub; [exact WR| lia| lia| lia]) ltac:(lia)) as (ipad & PD).
  exists ipad.
  apply ro_rw; [| eapply wr_at_sub; [exact WR| lia| cbn; lia| cbn; lia]].
  unfold isd_cells.
  apply ro_cells_cons; [apply ro_C8; [rewrite Z.add_0_r in C0; exact C0| lia| lia]|]. fix_addr (S + 8).
  apply ro_cells_cons; [apply ro_C4; [exact C8| lia| lia]|]. fix_addr (S + 12).
  apply ro_cells_cons; [apply ro_C4; [exact C12| lia| lia]|]. fix_addr (S + 16).
  apply ro_cells_cons; [apply ro_C4; [exact C16| lia| lia]|]. fix_addr (S + 20).
  apply ro_cells_cons; [apply ro_C4; [exact CRW| lia| lia]|]. fix_addr (S + 24).
  apply ro_cells_cons; [apply ro_C4; [exact C20| lia| lia]|]. fix_addr (S + 28).
  apply ro_cells_cons; [apply ro_C4; [exact C24| lia| lia]|]. fix_addr (S + 32).
  apply ro_cells_cons; [apply ro_C4; [exact C28| lia| lia]|]. fix_addr (S + 36).
  apply ro_cells_cons; [exact PD|]. fix_addr (S + 40).
  apply ro_C8; [exact C32| lia| lia].
Qed.

(* ===================================================================== *)
(** ** one byte: bytes_at and E1's cell *)
(* ===================================================================== *)
Lemma cell1_of_bytes : forall m a b, bytes_at psegs m a [b] -> MemRel.cell psegs m a 1 (bv_unsigned b).
Proof.
  intros m a b H. pose proof (bytes_at_bound _ _ _ _ H) as [A0 A1]. cbn [length] in A1.
  apply CellBridge.cell_ov. rewrite OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.PropExec.ov_rdn.
  pose proof (bytes_at_rdn psegs m a [b] 0 1 H ltac:(cbn; lia)) as R. rewrite Z.add_0_r in R.
  change (Z_to_bv 64 a) with (wa a). rewrite R. cbn [firstn skipn Z_to_le_bytes]. f_equal. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma bytes1_of_cell : forall m a v, MemRel.cell psegs m a 1 v -> 0 <= a < 2^64 -> bytes_at psegs m a [Z_to_bv 8 v].
Proof.
  intros m a v H Ha. apply CellBridge.cell_ov in H. apply CellBridge.ov_bytes_at; [lia| cbn; lia|].
  cbn [length]. change (wa a) with (Z_to_bv 64 a). rewrite H. reflexivity.
Qed.

(** the window's bytes, as a list, from E1's cells *)
Definition win_bytes (n : Z) (f : Z -> Z) : list byte := map (fun i => Z_to_bv 8 (f (Z.of_nat i))) (seq 0 (Z.to_nat n)).

Lemma win_bytes_length : forall n f, length (win_bytes n f) = Z.to_nat n.
Proof. intros. unfold win_bytes. rewrite length_map, length_seq. reflexivity. Qed.

Lemma win_rw_of : forall m W n f, MemRel.cells psegs m W 1 1 n f -> wr_at psegs m W n -> 0 <= W -> W + n <= 2^64 -> 0 <= n ->
  rw_cells psegs m W [CB (Z.to_nat n) (win_bytes n f)].
Proof.
  intros m W n f C WR W0 WH N0. split.
  - split; [cbn; split; [apply win_bytes_length| exact I]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact W0|]. split; [rewrite win_bytes_length; lia|].
    intros i Hi. rewrite win_bytes_length in Hi.
    assert (Ci : MemRel.cell psegs m (W + 1 * Z.of_nat i) 1 (f (Z.of_nat i))) by (apply C; lia).
    rewrite Z.mul_1_l in Ci. apply bytes1_of_cell in Ci; [| lia].
    destruct Ci as (_ & _ & Ci). specialize (Ci 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in Ci.
    rewrite Ci. cbn [nth_error]. unfold win_bytes. rewrite nth_error_map, nth_error_seq.
    replace (i <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact WR.
Qed.

Lemma win_cells_of_rw : forall m W n bs, rw_cells psegs m W [CB n bs] ->
  MemRel.cells psegs m W 1 1 (Z.of_nat n) (fun i => bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0))).
Proof.
  intros m W n bs [[[LEN _] B] _] i Hi. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. cbn [cell_wf] in LEN.
  assert (Bi : bytes_at psegs m (W + Z.of_nat (Z.to_nat i)) [nth (Z.to_nat i) bs (Z_to_bv 8 0)]).
  { rewrite <- (firstn_skipn (Z.to_nat i) bs) in B. apply bytes_at_app in B. destruct B as [_ B].
    rewrite length_firstn in B. replace (Nat.min (Z.to_nat i) (length bs)) with (Z.to_nat i) in B by lia.
    destruct (skipn (Z.to_nat i) bs) as [|b0 rest] eqn:E.
    - exfalso. apply (f_equal (@length byte)) in E. rewrite length_skipn in E. cbn in E. lia.
    - replace (nth (Z.to_nat i) bs (Z_to_bv 8 0)) with b0.
      + change (b0 :: rest) with ([b0] ++ rest) in B. apply bytes_at_app in B. destruct B as [B _]. exact B.
      + rewrite <- (firstn_skipn (Z.to_nat i) bs). rewrite app_nth2 by (rewrite length_firstn; lia).
        rewrite length_firstn. replace (Z.to_nat i - Nat.min (Z.to_nat i) (length bs))%nat with 0%nat by lia. rewrite E. reflexivity. }
  rewrite Z2Nat.id in Bi by lia. rewrite Z.mul_1_l. apply cell1_of_bytes. exact Bi.
Qed.

(* ===================================================================== *)
(** ** E1 cells survive agreement *)
(* ===================================================================== *)
Lemma cell_agree : forall m m' a w v, MemRel.cell psegs m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a < 2^64 -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell psegs m' a w v.
Proof.
  intros m m' a w v H AG A0 AH. unfold MemRel.cell in *. rewrite <- H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.rdn_ext.
  - unfold SymEx2Expr.zw. rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; lia). lia.
  - intros x Hx. unfold SymEx2Expr.zw in Hx. rewrite Z_to_bv_unsigned, bv_wrap_small in Hx by (unfold bv_modulus; lia).
    rewrite <- (Z_to_bv_bv_unsigned x). apply AG. lia.
Qed.

(** the window block (S + 68 .. S + 96) as updatewindow reads it *)
(* zlib 1.4: 4 padding bytes at S + 84, between wnext and window; the state outside the image, for their bytes *)
Lemma uw_cells_of : forall m S pv W s,
  IS6.is6_scalars m S (ISLayout.ISP pv W) s -> 0 <= S -> S + 7176 <= 2^64 -> wr_at psegs m S 7176 ->
  (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
  exists pad, rw_cells psegs m (S + 68) (uw_cells (is_wbits s) (is_wsize s) (is_whave s) (is_wnext s) pad W).
Proof.
  intros m S pv W s H S0 SH WR OUT. is6_open H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C56 & C60 & C64 & C68 & C72 & _).
  destruct (ro_pad m (S + 84) 4 ltac:(lia) ltac:(eapply wr_at_sub; [exact WR| lia| lia| lia]) ltac:(lia)) as (pad & PD).
  exists pad.
  apply ro_rw; [| eapply wr_at_sub; [exact WR| lia| cbn; lia| cbn; lia]].
  unfold uw_cells.
  apply ro_cells_cons; [apply ro_C4; [exact C56| lia| lia]|]. fix_addr (S + 72).
  apply ro_cells_cons; [apply ro_C4; [exact C60| lia| lia]|]. fix_addr (S + 76).
  apply ro_cells_cons; [apply ro_C4; [exact C64| lia| lia]|]. fix_addr (S + 80).
  apply ro_cells_cons; [apply ro_C4; [exact C68| lia| lia]|]. fix_addr (S + 84).
  apply ro_cells_cons; [exact PD|]. fix_addr (S + 88).
  apply ro_C8; [exact C72| lia| lia].
Qed.

(* ===================================================================== *)
(** ** writing back: the 32 scalars after inflateSetDictionary's stores *)
(* ===================================================================== *)
Lemma is6_set : forall m m' S pv W W' s (md hd ws wh wn : Z),
  IS6.is6_scalars m S (ISLayout.ISP pv W) s ->
  (forall x, S <= x < S + 7176 -> ~ (S + 8 <= x < S + 12) -> ~ (S + 24 <= x < S + 28) -> ~ (S + 68 <= x < S + 96) ->
     m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 8) 4 md -> MemRel.cell psegs m' (S + 24) 4 hd -> MemRel.cell psegs m' (S + 68) 4 (is_wbits s) ->
  MemRel.cell psegs m' (S + 72) 4 ws ->
  MemRel.cell psegs m' (S + 76) 4 wh -> MemRel.cell psegs m' (S + 80) 4 wn -> MemRel.cell psegs m' (S + 88) 8 W' ->
  0 <= S -> S + 7176 <= 2^64 ->
  IS6.is6_scalars m' S (ISLayout.ISP pv W') (iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext s wn) wh) ws) hd) md).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiSetdictKit ()) [] "#61,p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1!s[%;pB1000Q1:Q1;i201xpB1120g002]S1<Q!s%'g003;Q!s7-!s:%4\S1=f;f9g005iS1>f8f7O2f5O4!sG%74S1?g007OS1@f;f0O2g007kS1Af0g008GS1Bf;g008dS1C!uR/9BS1DQ!ul4Q1D!s%$!um&EO1S1FO1S1GO1S1HO1S1I!sA%J!u\%!s3%KO2O2!tK$9gS1LQ1?Q1@Q1Bf<Q1C!v0$S1MO2f1O2Q1Af1!sA,!tC+!t@&NO1S1OO1S1P!sz%O1Q!sw/=!s\'!sJ$QO1S1RO2f2!t#%2!sI,!u#$S!sj8>!tH1!tl$T!tM%UO1S1VO2f3!sw%3!sV3!t@$W!sS%X!t+'g00:@S1YQ1;f@g00:ZS1Zf4O1O1fAQ!s1'O3!x~%!s+8!y,%;YS1[g00<\S1\f<Q1Bf;Q1M!vx$=dS1]Q!s%'g00>C!wG,^f6O5Q1[Q1\f=!v|&RO2Q!s?0>!v<&V!s?$g00>bS1_f9O1!sI+?!uf3!vA%!{e$`O1S1a!t>%bO1S1c!t/%7!sd+!v|$?!v|1!s\$d!s\%eO1S1f!s\3AQ1Bf@!tB1!sb%2!y,+gO1S1hO1S1iO1S1jO1S1kO1S1l!st3BQ1BfA!u84g!zm/mO2Q!vj-Q1^!sB,nf>O5Q1@g00@<S1ofBO2!yN&CQ1K!wQ$@Z!t-'!tm&p!s6$!~o$qO2S1rO2!z,$!t`$FQ1BfDQ1oO2Q1nfCO5!sB5M!wY'A7S1sf@!wY%!sL3P!sL'BPS1t!sL;CQ!#4S$u!sT'CiS1v!sT;R!sL'EBS1w!sL;S!sL'F_S1x!tH>7O1S1y!sT'H9S1z!sT>!x6${!v6$g00IRS1|!sT>WO1S1}!sT'JlS1~!sT>HO1S20!sT'LFS21!sT;!{w%Q1_!sG;c!uG'M_S22!sL;f!sL'O9S23!sL;l!sL'PSS24!sL;!za$nfB!sB7X!uK'QmS25!uy>!{g/NO1S26!{N+27!tU'SFS28!skDDQ26O1S29!sf':!sf'T_S2;!sf>IO1S2<!sT'V:S2=!t<F1F!ty,>!sc'WUS2?!ufJE!~O-2@!vP'XoS2!~{+D!s%-2!s%4DQ!#5C$O1S2B!ss,!s}/C!spFeO1S2D!sf9EfDg00Z=S2F!uL$4!uN=8!sX%G!u?$Q2AQ2CQ!sf&[YS2H!sfCU!sf%I!vi']6S2J!wNGT!t},K!sc'^RS2L!scAb!sY%!#5-'_oS2N!sY=2BO1S2O!sT'aIS2P!sT>DO1S2Q!sT'bbS2R!uBGd!uB,!#5#'d<S2T!scAk!sY%U!wB%1B!z/9!xu+hO!xW4VO2g00eUS2W!s^$4O1S2Xg00f2S2Y!tL$2O2!{<F!s%-!}A'!t0%Z!s1,[!uQ'gKS2\!~8G!sc-]!sc'hdS2^!|zG2Q!#D:/2_!sh'j=S2`!sh>iO1S2a!sT'kUS2b!sT;q!sL'm1S2c!sL%g00nMS2d!#Bc%!s$^Q1=fFfEQ1>fDfB!wq$niS2eg010DS2fg011cS2gg013?S2hg014[S2ifAf<O2f=O2f>O2f?O2f@O2O4f:!u5&HQ1BfF!#>8'E!uQ/IQ1BfG!#>8&Q1sfC!ur1!sG'!#>3$Q1t!sG;!#=~$Q1v!sG;!#=y$Q1w!sG;!{s%Q1x!sG;!#=g$Q1z!sG;!#=Z$Q1|!sG;!#=M$Q1~!sG:!#=@%Q21!sh;!#=;+!sG:!#=;$Q22!sG;!#=6$Q23!sG;!#=1$Q24!sG;m!x7>!#=+$Q25!uX;!#<`$Q28!sG;!#<A$Q2;!sG;!#<4$Q2=!sG;!#;p$Q2?!sG;!#;O$!#96+GQ2F!sR$4!sT7G!sT5H!sT=!#9R$Q2J!tK;!#96$Q2L!sG;!{r&2N!sG;!#8o$Q2P!sG;!#8b$Q2R!sG;!{Q&2T!sG;!#84/GQ2VO2Q2WQ2XQ2Y!sZ$2!#7O0!s^'!#6t$Q2\!t#;!#6X$Q2^!sG;!#67$Q2`!sG;!#6&$Q2b!sG:!#5}%Q2c!sG&!#5sh!t4'JQ1BfH!#4`-D!tU1!sG'!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`+!sG9!#4`,!sh:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`%F!sB7!#4`+!uX:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`2HQ2F!sR$4!sT7G!sT5H!sT=!#4`+!tK:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`+!sG:!#4`/H!#4`1D!#4`4!s^'!#4`+!t#:!#4`+!sG:!#4`+!sG:!#4`+!sG9!#4`,!sG%!#4`dQ1=fJfIQ1>fHfFO2Q2eQ2fQ2gQ2hQ2ifEf@O2fAO2fBO2fCO2fDO2O4f0!th&LQ1BfJ!#5<-F!u11MQ1BfK!#5<-G!sG9!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<+!sG9!#5<,!sh:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<%I!sB7!#5<+!uX:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<2KQ2F!sR$4!sT7G!sT5H!sT=!#5<+!tK:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5<+!sG:!#5</K!#5<1G!#5<4!s^'!#5<+!t#:!#5<+!sG:!#5<+!sG:!#5<+!sG9!#5<,!sG%!#5<f!t2'NQ1BfL!#4=-H!tS1!sG'!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=+!sG9!#4=,!sh:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=%J!sB7!#4=+!uX:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=2LQ2F!sR$4!sT7G!sT5H!sT=!#4=+!tK:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=+!sG:!#4=/L!#4=1H!#4=4!s^'!#4=+!t#:!#4=+!sG:!#4=+!sG:!#4=+!sG9!#4=,!sG%!#4=bQ1=fNfMQ1>fLfJ!#BQ4IfDO2fEO2fFO2fGO2fH!#BQ/PQ1BfN!#4q-J!u/1QQ1BfO!#4q-K!sG9!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q+!sG9!#4q,!sh:!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q%M!sB7!#4q+!uX:!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q2OQ2F!sR$4!sT7G!sT5H!sT=!#4q+!tK:!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q+!sG:!#4q/O!#4q1K!#4q4!s^'!#4q+!t#:!#4q+!sG:!#4q+!sG:!#4q+!sG9!#4q,!sG%!#4qd!t0'RQ1BfP!#3r-L!tQ1!sG'!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r+!sG9!#3r,!sh:!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r%N!sB7!#3r+!uX:!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r2PQ2F!sR$4!sT7G!sT5H!sT=!#3r+!tK:!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r+!sG:!#3r/P!#3r1L!#3r4!s^'!#3r+!t#:!#3r+!sG:!#3r+!sG:!#3r+!sG9!#3r,!sG%!#3r`Q1=fRfQQ1>fPfN!#Ac4MfHO2fIO2fJO2fKO2fL!#Ac/TQ1BfR!#4N-N!u,1UQ1BfS!#4N-O!sG9!#4N+!sG:!#4N+!sG:!#4N+!sG:!#4N+!sG9!#4N,!sh:!#4N+!sG:!#4N+!sG:!#4N+!sG:!#4N+!sG:!#4N%Q!sB7!#4N+!uX:!#4N+!sG:!#4N+!sG:!#4N+!sG:!#4N+!sG:!#4N2SQ2F!sR$4!sT7G!sT5H!sT=!#4N+!tK:!#4N+!sG:!#4N+!sG:!#4N+!sG:!#4N+!sG:!#4N+!sG:!#4N/S!#4N1O!#4N4!s^'!#4N+!t#:!#4N+!sG:!#4N+!sG:!#4N+!sG9!#4N,!sG%!#4Nb!t-'VQ1BfT!#3O-P!tO1!sG'!#3O+!sG:!#3O+!sG:!#3O+!sG:!#3O+!sG9!#3O,!sh:!#3O+!sG:!#3O+!sG:!#3O+!sG:!#3O+!sG:!#3O%R!sB7!#3O+!uX:!#3O+!sG:!#3O+!sG:!#3O+!sG:!#3O+!sG:!#3O2TQ2F!sR$4!sT7G!sT5H!sT=!#3O+!tK:!#3O+!sG:!#3O+!sG:!#3O+!sG:!#3O+!sG:!#3O+!sG:!#3O/T!#3O1P!#3O4!s^'!#3O+!t#:!#3O+!sG:!#3O+!sG:!#3O+!sG9!#3O,!sG%!#3O^Q1=fVfUQ1>fTfR!#@u4QfLO2fMO2fNO2fOO2fP!#@u/XQ1BfV!#4'-R!u'1YQ1BfW!#4'-S!sG9!#4'+!sG:!#4'+!sG:!#4'+!sG9!#4',!sh:!#4'+!sG:!#4'+!sG:!#4'+!sG:!#4'+!sG:!#4'%U!sB7!#4'+!uX:!#4'+!sG:!#4'+!sG:!#4'+!sG:!#4'+!sG:!#4'2WQ2F!sR$4!sT7G!sT5H!sT=!#4'+!tK:!#4'+!sG:!#4'+!sG:!#4'+!sG:!#4'+!sG:!#4'+!sG:!#4'/W!#4'1S!#4'4!s^'!#4'+!t#:!#4'+!sG:!#4'+!sG:!#4'+!sG9!#4',!sG%!#4'`!t+'ZQ1BfX!#3+-T!tM1!sG'!#3++!sG:!#3++!sG:!#3++!sG9!#3+,!sh:!#3++!sG:!#3++!sG:!#3++!sG:!#3++!sG:!#3+%V!sB7!#3++!uX:!#3++!sG:!#3++!sG:!#3++!sG:!#3++!sG:!#3+2XQ2F!sR$4!sT7G!sT5H!sT=!#3++!tK:!#3++!sG:!#3++!sG:!#3++!sG:!#3++!sG:!#3++!sG:!#3+/X!#3+1T!#3+4!s^'!#3++!t#:!#3++!sG:!#3++!sG:!#3++!sG9!#3+,!sG%!#3+\Q1=fZfYQ1>fXfV!#@/4UfPO2fQO2fRO2fSO2fT!#@//\Q1BfZ!#3`-V!u%1]Q1Bf[!#3`-W!sG9!#3`+!sG:!#3`+!sG9!#3`,!sh:!#3`+!sG:!#3`+!sG:!#3`+!sG:!#3`+!sG:!#3`%Y!sB7!#3`+!uX:!#3`+!sG:!#3`+!sG:!#3`+!sG:!#3`+!sG:!#3`2[Q2F!sR$4!sT7G!sT5H!sT=!#3`+!tK:!#3`+!sG:!#3`+!sG:!#3`+!sG:!#3`+!sG:!#3`+!sG:!#3`/[!#3`1W!#3`4!s^'!#3`+!t#:!#3`+!sG:!#3`+!sG:!#3`+!sG9!#3`,!sG%!#3`^!t&'^Q1Bf\!~a/X!tK1!sG'!~a,!sG:!~a,!sG9!~a-!sh:!~a,!sG:!~a,!sG:!~a,!sG:!~a,!sG:!~a&Z!sB7!~a,!uX:!~a,!sG:!~a,!sG:!~a,!sG:!~a,!sG:!~a3\Q2F!sR$4!sT7G!sT5H!sT=!~a,!tK:!~a,!sG:!~a,!sG:!~a,!sG:!~a,!sG:!~a,!sG:!~a0\!~a2X!~a5!s^'!~a,!t#:!~a,!sG:!~a,!sG:!~a,!sG9!~a-!sG%!~a[Q1=f^f]Q1>f\fZ!#?A4YfTO2fUO2fVO2fWO2fX!#?A/`Q1Bf^!#3=-Z!u#1aQ1Bf_!#3=-[!sG9!#3=+!sG9!#3=,!sh:!#3=+!sG:!#3=+!sG:!#3=+!sG:!#3=+!sG:!#3=%]!sB7!#3=+!uX:!#3=+!sG:!#3=+!sG:!#3=+!sG:!#3=+!sG:!#3=2_Q2F!sR$4!sT7G!sT5H!sT=!#3=+!tK:!#3=+!sG:!#3=+!sG:!#3=+!sG:!#3=+!sG:!#3=+!sG:!#3=/_!#3=1[!#3=4!s^'!#3=+!t#:!#3=+!sG:!#3=+!sG:!#3=+!sG9!#3=,!sG%!#3=\!t$'bQ1Bf`!~>/\!tI1!sG'!~>,!sG9!~>-!sh:!~>,!sG:!~>,!sG:!~>,!sG:!~>,!sG:!~>&^!sB7!~>,!uX:!~>,!sG:!~>,!sG:!~>,!sG:!~>,!sG:!~>3`Q2F!sR$4!sT7G!sT5H!sT=!~>,!tK:!~>,!sG:!~>,!sG:!~>,!sG:!~>,!sG:!~>,!sG:!~>0`!~>2\!~>5!s^'!~>,!t#:!~>,!sG:!~>,!sG:!~>,!sG9!~>-!sG%!~>YQ1=fbfaQ1>f`f^!#>S4]fXO2fYO2fZO2f[O2f\!#>S/dQ1Bfb!~r/^!t}1eQ1Bfc!~r/_!sG8!~r-!sG9!~r-!sG:!~r,!sG:!~r,!sG:!~r,!sG:!~r&a!sB7!~r,!uX:!~r,!sG:!~r,!sG:!~r,!sG:!~r,!sG:!~r3cQ2F!sR$4!sT7G!sT5H!sT=!~r,!tK:!~r,!sG:!~r,!sG:!~r,!sG:!~r,!sG:!~r,!sG:!~r0c!~r2_!~r5!s^'!~r,!t#:!~r,!sG:!~r,!sG:!~r,!sG9!~r-!sG%!~r[!s~'fQ1Bfd!}s/`!tG1!sG&!}s-!sG9!}s-!sG:!}s,!sG:!}s,!sG:!}s,!sG:!}s&b!sB7!}s,!uX:!}s,!sG:!}s,!sG:!}s,!sG:!}s,!sG:!}s3dQ2F!sR$4!sT7G!sT5H!sT=!}s,!tK:!}s,!sG:!}s,!sG:!}s,!sG:!}s,!sG:!}s,!sG:!}s0d!}s2`!}s5!s^'!}s,!t#:!}s,!sG:!}s,!sG:!}s,!sG9!}s-!sG%!}sWQ1=fffeQ1>fdfb!#=e4af\O2f]O2f^O2f_O2f`!#=e/hQ1Bff!~O/b!t{1iQ1Bfg!~O/c!sG8!~O-!sG:!~O,!sG:!~O,!sG:!~O,!sG:!~O&e!sB7!~O,!sc9!~O-!sG:!~O,!sG:!~O,!sG:!~O,!sG:!~O3gQ2F!sR$4!sT7G!sT5H!sT=!~O,!tK:!~O,!sG:!~O,!sG:!~O,!sG:!~O,!sG:!~O,!sG:!~O0g!~O2c!~O5!s^'!~O,!t#:!~O,!sG:!~O,!sG:!~O,!sG9!~O-!sG%!~OY!s|'jQ1Bfh!}P/d!tE1!sG&!}P-!sG:!}P,!sG:!}P,!sG:!}P,!sG:!}P&f!sB7!}P,!sc9!}P-!sG:!}P,!sG:!}P,!sG:!}P,!sG:!}P3hQ2F!sR$4!sT7G!sT5H!sT=!}P,!tK:!}P,!sG:!}P,!sG:!}P,!sG:!}P,!sG:!}P,!sG:!}P0h!}P2d!}P5!s^'!}P,!t#:!}P,!sG:!}P,!sG:!}P,!sG9!}P-!sG%!}PUQ1=fjfiQ1>fhff!#<w4ef`O2faO2fbO2fcO2fd!#<w/lQ1Bfj!~+/f!ty1mQ1Bfk!~+/g!sG9!~+,!sG:!~+,!sG:!~+,!sG:!~+&i!sB7!~+,!sc9!~+-!sG:!~+,!sG:!~+,!sG:!~+,!sG:!~+3kQ2F!sR$4!sT7G!sT5H!sT=!~+,!tK:!~+,!sG:!~+,!sG:!~+,!sG:!~+,!sG:!~+,!sG:!~+0k!~+2g!~+5!s^'!~+,!t#:!~+,!sG:!~+,!sG:!~+,!sG9!~+-!sG%!~+W!sz'nQ1Bfl!},/h!tC1!sG'!},,!sG:!},,!sG:!},,!sG:!},&j!sB7!},,!sc9!},-!sG:!},,!sG:!},,!sG:!},,!sG:!},3lQ2F!sR$4!sT7G!sT5H!sT=!},,!tK:!},,!sG:!},,!sG:!},,!sG:!},,!sG:!},,!sG:!},0l!},2h!},5!s^'!},,!t#:!},,!sG:!},,!sG:!},,!sG9!},-!sG%!},SQ1=fnfmQ1>flfj!#<14ifdO2feO2ffO2fgO2fh!#<1/pQ1Bfn!}a/j!tw1qQ1Bfo!}a/k!sG9!}a,!sG:!}a,!sG:!}a&m!sB7!}a,!sc9!}a-!sG:!}a,!sG:!}a,!sG:!}a,!sG:!}a3oQ2F!sR$4!sT7G!sT5H!sT=!}a,!tK:!}a,!sG:!}a,!sG:!}a,!sG:!}a,!sG:!}a,!sG:!}a0o!}a2k!}a5!s^'!}a,!t#:!}a,!sG:!}a,!sG:!}a,!sG9!}a-!sG%!}aU!sx'rQ1Bfp!|b/l!tA1!sG'!|b,!sG:!|b,!sG:!|b&n!sB7!|b,!sc9!|b-!sG:!|b,!sG:!|b,!sG:!|b,!sG:!|b3pQ2F!sR$4!sT7G!sT5H!sT=!|b,!tK:!|b,!sG:!|b,!sG:!|b,!sG:!|b,!sG:!|b,!sG:!|b0p!|b2l!|b5!s^'!|b,!t#:!|b,!sG:!|b,!sG:!|b,!sG9!|b-!sG%!|bQQ1=frfqQ1>fpfn!#;C4mfhO2fiO2fjO2fkO2fl!#;C/tQ1Bfr!}>/n!tu1uQ1Bfs!}>/o!sG9!}>,!sG:!}>&q!sB7!}>,!sc9!}>-!sG:!}>,!sG:!}>,!sG:!}>,!sG:!}>3sQ2F!sR$4!sT7G!sT5H!sT=!}>,!tK:!}>,!sG:!}>,!sG:!}>,!sG:!}>,!sG:!}>,!sG:!}>0s!}>2o!}>5!s^'!}>,!t#:!}>,!sG:!}>,!sG:!}>,!sG9!}>-!sG%!}>S!sv'vQ1Bft!|?/p!t?1!sG'!|?,!sG:!|?&r!sB7!|?,!sc9!|?-!sG:!|?,!sG:!|?,!sG:!|?,!sG:!|?3tQ2F!sR$4!sT7G!sT5H!sT=!|?,!tK:!|?,!sG:!|?,!sG:!|?,!sG:!|?,!sG:!|?,!sG:!|?0t!|?2p!|?5!s^'!|?,!t#:!|?,!sG:!|?,!sG:!|?,!sG9!|?-!sG%!|?OQ1=fvfuQ1>ftfr!#:U4qflO2fmO2fnO2foO2fp!#:U/xQ1Bfv!|s/r!ts1yQ1Bfw!|s/s!sG9!|s&u!sB7!|s,!sc9!|s-!sG:!|s,!sG:!|s,!sG:!|s,!sG:!|s3wQ2F!sR$4!sT7G!sT5H!sT=!|s,!tK:!|s,!sG:!|s,!sG:!|s,!sG:!|s,!sG:!|s,!sG:!|s0w!|s2s!|s5!s^'!|s,!t#:!|s,!sG:!|s,!sG:!|s,!sG9!|s-!sG%!|sQ!st'zQ1Bfx!{t/t!t=1!sG'!{t&v!sB7!{t,!sc9!{t-!sG:!{t,!sG:!{t,!sG:!{t,!sG:!{t3xQ2F!sR$4!sT7G!sT5H!sT=!{t,!tK:!{t,!sG:!{t,!sG:!{t,!sG:!{t,!sG:!{t,!sG:!{t0x!{t2t!{t5!s^'!{t,!t#:!{t,!sG:!{t,!sG:!{t,!sG9!{t-!sG%!{tMQ1=fzfyQ1>fxfv!#9g4ufpO2fqO2frO2fsO2ft!#9g/|Q1Bfz!|P/v!tq1}Q1Bf{!|P+y!sB7!|P,w!sc8!|P-!sG:!|P,!sG:!|P,!sG:!|P,!sG:!|P3{Q2F!sR$4!sT7G!sT5H!sT=!|P,!tK:!|P,!sG:!|P,!sG:!|P,!sG:!|P,!sG:!|P,!sG:!|P0{!|P2w!|P5!s^'!|P,!t#:!|P,!sG:!|P,!sG:!|P,!sG9!|P-!sG%!|PO!sr'~Q1Bf|!{Q+z!t6/!sB'!{Q,x!tW1!sG&!{Q-!sG:!{Q,!sG:!{Q,!sG:!{Q,!sG:!{Q3|Q2F!sR$4!sT7G!sT5H!sT=!{Q,!tK:!{Q,!sG:!{Q,!sG:!{Q,!sG:!{Q,!sG:!{Q,!sG:!{Q0|!{Q2x!{Q5!s^'!{Q,!t#:!{Q,!sG:!{Q,!sG:!{Q,!sG9!{Q-x!{QPQ1=f~f}Q1>f|fz!#8y4yftO2fuO2fvO2fwO2fx!#8y-p+01AQ1Bf~!|0+|!tm-p+0!vl$p+01@!|6/{!u<0!sM1!|<-!sM@!|B,!sM@!|H,!sM@!|N,!sM@!|T2!s<&F!s[$4!s]=G!s]8H!s]C!|f,!tc@!|l,!sM@!|r,!sM@!|x,!sM@!|~,!sM@!}+,!sM@!}2/!s9&!}50{!}54!sg2!};,!t6@!}A,!sM@!}G,!sM@!}M,!sM?!}S-{!}SR!sv-C!sv&A!|V/|!tE4!sM,!|V-!sM@!|V,!sM@!|V,!sM@!|V,!sM@!|V6AQ2F!s[$4!s]=G!s]8H!s]C!|V,!tc@!|V,!sM@!|V,!sM@!|V,!sM@!|V,!sM@!|V,!sM@!|V3A!|V2|!|V8!sg-!|V,!t6@!|V,!sM@!|V,!sM@!|V,!sM?!|V-|!|VNQ1=!sn$p!}K%>!ss$f~!#;24}fxO2fyO2fzO2f{O2f|!#;22E!t[&C!};/~!u&4F!sM&D!};-p+01@!sP?!}>+!sPD!}A+!sPD!}D+!sPD!}G6DQ2F!s^'4!s`=G!s`8H!s`F!}M+!tlD!}P+!sPD!}S+!sPD!}V+!sPD!}Y+!sPD!}\+!sPD!}_3D!}_1!sf'2!}b4!sj-!}b+!t<D!}e+!sPD!}h+!sPD!}k+!sPC!}n,!sP,!}qK!sw-G!sw&E!|c2A!tI4!sP-!|c0!sP@!|c0!sP@!|c0!sP@!|c6E!|c&A!|%6!s`-G!s`8H!s`F!|c0!tl@!|c0!sP@!|c0!sP@!|c0!sP@!|c0!sP@!|c0!sP@!|c3E!|c5A!|c8!sj-!|c0!t<@!|c0!sP@!|c0!sP@!|c0!sP?!|c1A!|cL!#;T%Gp!}Y%>!st$p+01C!#;W3p+01Bf|O2f}O2f~O2p!}u$!s,$A!#;`2I!th&G!}T2C!u:4J!sP&H!}T2D!sP?!}T0!sP@!}T0!sP@!}T6H!}T&D!|r6!s`-G!s`8H!s`F!}T0!tl@!}T0!sP@!}T0!sP@!}T0!sP@!}T0!sP@!}T0!sP@!}T3H!}T5D!}T8!sj-!}T0!t<@!}T0!sP@!}T0!sP@!}T0!sP?!}T1D!}TN!su-K!su&I!|72E!tG4!sP-!|70!sP@!|70!sP@!|76I!|7&E!{U6!s`-G!s`8H!s`F!|70!tl@!|70!sP@!|70!sP@!|70!sP@!|70!sP@!|70!sP@!|73I!|75E!|78!sj-!|70!t<@!|70!sP@!|70!sP@!|70!sP?!|71E!|7J!#:c%Kp!}'%>!sr$p+01G!#:c7!#BO%2p+01B!s,%C!s,%D!s,%E!#:l2M!to&K!}12G!uA4N!sP&L!}12H!sP?!}10!sP@!}16L!}1&H!|O6!s`-G!s`8H!s`F!}10!tl@!}10!sP@!}10!sP@!}10!sP@!}10!sP@!}10!sP@!}13L!}15H!}18!sj-!}10!t<@!}10!sP@!}10!sP@!}10!sP?!}11!&qUJ!ss0O!ss&M!{c2I!tE4!sP-!{c0!sP@!{c6M!{c&I!{%6!s`-G!s`8H!s`F!{c0!tl@!{c0!sP@!{c0!sP@!{c0!sP@!{c0!sP@!{c0!sP@!{c3M!{c5I!{c8!sj-!{c0!t<@!{c0!sP@!{c0!sP@!{c0!sP?!{c1I!{cH!#9l%Op!|U%>!sp$p+01K!#9l7!#@H%2p+01F!s,%G!s,%H!s,%I!#9l2Q!tm&O!|]2K!u?4R!sP&P!|]2L!sP?!|]6P!|]&L!{{6!s`-G!s`8H!s`F!|]0!tl@!|]0!sP@!|]0!sP@!|]0!sP@!|]0!sP@!|]0!sP@!|]3P!|]5L!|]8!sj-!|]0!t<@!|]0!sP@!|]0!sP@!|]0!sP?!|]1!&i2H!sq0S!sq&Q!{72M!tC4!sP-!{76Q!{7&M!zU6!s`-G!s`8H!s`F!{70!tl@!{70!sP@!{70!sP@!{70!sP@!{70!sP@!{70!sP@!{73Q!{75M!{78!sj-!{70!t<@!{70!sP@!{70!sP@!{70!sP?!{71M!{7F!#8l%Sp!|#%>!sn$p+01O!#8l7!#>J%2p+01J!s,%K!s,%L!s,%M!#8l2U!tk&S!|12O!u=4V!sP&T!|18T!|1&P!{O6!s`-G!s`8H!s`F!|10P!tl?!|10!sP@!|10!sP@!|10!sP@!|10!sP@!|10!sP@!|13T!|15P!|18!sj-!|10!t<@!|10!sP@!|10!sP@!|10!sP?!|11!&`UF!so0W!so&U!zc8U!zc&Q!z%6!s`-G!s`8H!s`F!zc0Q!u]4!sP-!zc0!sP@!zc0!sP@!zc0!sP@!zc0!sP@!zc0!sP@!zc3U!zc5Q!zc8!sj-!zc0!t<@!zc0!sP@!zc0!sP@!zc0!sP?!zc1Q!zcD!#7l%Wp!{Q%>!sl$p+01S!#7l7!#<L%2p+01N!s,%O!s,%P!s,%Q!#7l2Y!ti&W!{]8W!{]&S!z{6Z!s`&X!{]8X!{]&T!s`A!{]0T!vW4!sP-!{]0!sP@!{]0!sP@!{]0!sP@!{]0!sP@!{]0!sP@!{]3X!{]5T!{]8!sj-!{]0!t<@!{]0!sP@!{]0!sP@!{]0!sP?!{]1!&WfD!sm0[!sm&Y!z#8Y!z#&U!z#6!s`-!z#0U!ty4!sP-!z#0!sP@!z#0!sP@!z#0!sP@!z#0!sP@!z#0!sP@!z#3Y!z#5U!z#8!sj-!z#0!t<@!z#0!sP@!z#0!sP@!z#0!sP?!z#1U!z#B!#6\%[p!zk%>!sj$p+01W!#6\7Vp!#6@$p+01R!s,%S!s,%T!s,%U!#6\2]!tg&[!zy8[!zy&W!zy6^!s`&\!zy2X!us4!sP-!zy0!sP@!zy0!sP@!zy0!sP@!zy0!sP@!zy0!sP@!zy3\!zy5X!zy8!sj-!zy0!t<@!zy0!sP@!zy0!sP@!zy0!sP?!zy1!&NEB!sk0_!sk&]!yC2Y!t=4!sP-!yC0!sP@!yC0!sP@!yC0!sP@!yC0!sP@!yC0!sP@!yC3]!yC5Y!yC8!sj-!yC0!t<@!yC0!sP@!yC0!sP@!yC0!sP?!yC1Y!yC@!#5<%_p!z,%>!sh$p+01[!#5<7Zp!#4x$p+01V!s,%W!s,%X!s,%Y!#5<2a!te&_!z=2[!u74b!sP&`!z=2\!sP?!z=0!sP@!z=0!sP@!z=0!sP@!z=0!sP@!z=3`!z=5\!z=8!sj-!z=0!t<@!z=0!sP@!z=0!sP@!z=0!sP?!z=1!&DJ@!si0c!si&a!xo2]!t;4!sP-!xo0!sP@!xo0!sP@!xo0!sP@!xo0!sP@!xo3a!xo5]!xo8!sj-!xo0!t<@!xo0!sP@!xo0!sP@!xo0!sP?!xo1]!xo>!#4+%!sN$b!#4+%ap+01_!#4+7!#6L%2p+01Z!s,%[!s,%\!s,%]!#4+2e!tc&c!yi2_!u54f!sP&d!yi2`!sP?!yi0!sP@!yi0!sP@!yi0!sP@!yi3d!yi5`!yi8!sj-!yi0!t<@!yi0!sP@!yi0!sP@!yi0!sP?!yi1!&:=>!sg0g!sg&e!xC2a!t94!sP-!xC0!sP@!xC0!sP@!xC0!sP@!xC3e!xC5a!xC8!sj-!xC0!t<@!xC0!sP@!xC0!sP@!xC0!sP?!xC1a!xC<!#3+%gp!y%%>!sd$p+01c!#3+7!#4N%!~o$^!s,%_!s,%`!s,%a!#3+2i!ta&g!y=2c!u34j!sP&h!y=2d!sP?!y=0!sP@!y=0!sP@!y=3h!y=5d!y=8!sj-!y=0!t<@!y=0!sP@!y=0!sP@!y=0!sP?!y=1!&/v<!se0k!se&i!wo2e!t74!sP-!wo0!sP@!wo0!sP@!wo3i!wo5e!wo8!sj-!wo0!t<@!wo0!sP@!wo0!sP@!wo0!sP?!wo1e!wo:!~+&kp!xS%!~+$!}n$g!~+8fp!}h%p+01b!s,%c!s,%d!s,%e!~+3m!t_&k!xi2g!u14n!sP&l!xi2h!sP?!xi0!sP@!xi3l!xi5h!xi8!sj-!xi0!t<@!xi0!sP@!xi0!sP@!xi0!sP?!xi1!%}E:!sc0o!sc&m!wC2i!t54!sP-!wC0!sP@!wC3m!wC5i!wC8!sj-!wC0!t<@!wC0!sP@!wC0!sP@!wC0!sP?!wC1i!wC8!}+&op!w}%!}+$mp+01k!}+8jp!|h%p+01f!s,%g!s,%h!s,%i!}+221!t]&o!x=2k!u/322!sP%20!x=2l!sP?!x=220!x=5l!x=7!sj/!x=0!t<@!x=0!sP@!x=0!sP@!x=0!sP?!x=1!%rZ8!sa03!sa&1!vo2m!t34!sP-!vo31!vo5m!vo8!sj-!vo0!t<@!vo0!sP@!vo0!sP@!vo0!sP?!vo1m!vo6!|+%23p!wO%>!s^$!{4$!|+8np!{h%p+01j!s,%k!s,%l!s,%m!|+35!t[&3!wi2o!u,46!sP&4!wi54!wi420!wi8!sj-!wi/!sT$!sP<!wi/!sPA!wi/!sPA!wi/!sP@!wi0!sP&!wi3!s_-7!s_&5!vC55!vC51!vC8!sj-!vC01!tu4!sP-!vC0!sP@!vC0!sP@!vC0!sP?!vC11!vC4!{+&7p!vy%!{+$5p+023!{+72!zh'!{8$!s,%o!s,$20!s,%1!{+39!tY&7!w=57!w=53!w=8:!sW&8!w=24!uo4!sP-!w=0!sP@!w=0!sP@!w=0!sP?!w=14!w=6!s]-;!s]&9!uU25!t/4!sP-!uU0!sP@!uU0!sP@!uU0!sP?!uU15!uU2!yj&;p!v1%!yj$9p+027!yj86p!yN%p+022!s,%3!s,%4!s,%5!yj3=!tW&;!vO27!u%4>!sP&<!vO28!sP?!vO0!sP@!vO0!sP?!vO18!vO4!s[-?!s[&=!u%29!t,4!sP-!u%0!sP@!u%0!sP?!u%19!u%0!xP&?!u[&!xP$!xb%!xP8:p!x4%p+026!s,%7!s,%8!s,%9!xP3A!tU&?!u{2;!u#4!#3S&@!u{2<!sP?!u{0!sP?!u{1<!u{2!sY-!%A|%2A!tU2=!t'4!sP-!tU0!sP?!tU1=!tU-!wP&C!u,&!wP$Ap+02?!wP8!}B%!w;%:!s,%;!s,%<!s,%=!wP3!%Bp%2C!uO2?!t}4!%:/%2!%:Y12@!sP>!uO1!%:Y-!sW0!%1M%2!%1w12!%1w3!sP-!t%1!%1w+!vP&G!tW&!v0$Ep+02!%1W72!{t%!v;%>!s,%?!s,%!%1`$2!%1`22!%1`%2G!t{2!%1`32!%%F%2!%%F12!%%F+!sU0!$xd%2!$xd12!$xd&!uP&K!t%&!uP$I!tX$!uP8F!u4&p+02!$xD$2!$xD$2!$xD$2!$xD22!$xD%2K!tO2!+op&g0167S2j!sX,!$p\%2MQ1oO2S2kQ1np+02L!v$2!sN-!#d|$p+02HO5S2l!sN;PO2S2mQ1^Q1tp+02IO1O5S2n!sV;uO2S2o!sV$v!sV-p!sV;R!tV+GO5S2q!sN;SO2S2r!s~$x!s~-s!sV;yO2S2t!sV$z!sV-u!sV;{O2S2vQ1nQ1|!sV-w!sV;}O2S2x!sV$~!sV-y!sV:20O2S2zQ1nQ21!sV-{!t-;V!xh%1_!sS-|!sS;c!vc+FO5S2}!sN;f!sN+EO5S2~!sN;l!sN+DO5S30!sN;!%dZ$p+02JO5S31!sN;XO2S32!us$5!uF,33!vK;7O2S34!{`$8!sV-!{3;2:O2S36!sV$;!sV-7!sV;<O2S38!sV$=!sV-9!sV;>O2S3:!sV$?!sV-;!sV;@O2S3<Q!$>602!$y'%!sd$4S3=O5S3>!si;GO2S3?!si6H!si-@O5S3A!si;IO2S3B!u+$J!u+-C!sV;KO2S3D!sV$L!sV-E!sV;MO2S3F!sV$N!sV-G!sV;OO2S3H!sV$P!sV-I!sV;QO2S3J!sV$R!sV-K!sV;SO2S3L!sV$T!sV-M!sV;UO2S3N!#MB/!$ya$S3O!#ME/I!#ME$S3PO5S3Q!sv;[O2S3R!tN$\!tN-S!sV;]O2S3T!sV$^!sV-U!sV;_O2S3V!sV$`!sV-W!sV;aO2S3X!sV$b!#:75Ip!#9z/p+02!$xn$2!$xn$2HO2S3YO1S3ZO5S3[!t6:1qO2S3\!t6$cQ!sW%]O5S3^Q2dO2S3!u-$`O2S3!t`$bO2S3cO2S3!sD$eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3!tH$rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2g016RS40p+02O!uP%!#<-+p!#T^$<!uq$@!ui&N!#<T$41f0O2Q1Af0Q1BQ41g017iS42Q1nO1S43!#F>$!w+$f1g018IS44!sp0O!sp&5f1O2S46!,wP&Q45Q43O2S47O2S48!#@0$!sF11M!t-%S49g0190S4:Q46Q48!sN3<f0pB0120Q1MO1S4;O2S4<!uo$9YS4=Q46O1g01:7S4>!,{S&A!s^0A!s=&4=!t$$f0O2O1i211y!sH$1!sN%S4?f1!u`$:\S4@Q1<!uM%AQ47Q4<g01;6S4B!,|d1!s%$B!t=0!s19!s_'!t$$g01;\!,}M&1<?Q1B!tf&4O2i221m!s]$2i231n!s1$3S4C!vv$5!sh%Q45O2Q43Q4;g01<cS4Dg01=HS4E!tg,42Q42!t_:4E!so'2f0O1O2!u|'FQ1nQ1M!sD&!wn$<S4GOBO<O6f0O4S4HQ!w|$=gQ1!&[U$S4I!w,$oQ1pO!,uT$!&eR&!s<%rO2!,z^-S4J!sK'pO2S4K!#DF$>O!sw%f1O3pB0000i242Ha!ti$4S4LQ!sP$!sa'!s{/!sF$M!vq+?3S4Ng01?SS4O!y6$@?S4PQ!s3'_!sM%A=S4QQ1<f2O2!xi$A[Q1<O1O4S4Rg01B9S4S!s8$g01BWS4Tg01C;S4U!s;'CfS4Vg01DES4WQ4Wg01DeS4Xg01EES4YQ!sQ&Q4VQ!sG$Q!sB%iS4Z!sB:FMS4[!tn%G8S4\!s1&[S4]!uV$!|h$^g01H>S4_!s9$!}=$`O3S4ag01HaS4bQ!sT&!,yj%2S4cO4g01IHS4dO7Q!tM9Q!tH$Q4cg01IhS4eQ!tN$Q4aQ!t9&MO2S4fO3S4gO4Q4dO7S4hO7g01JOS4iQ4WO1Q!un9!tBB^Q4bQ4c!s|&!toCQ!tj,^!tj'KO2O3S4j!si&O7S4kO8g01K1!sr,XO2S4lg01KSf0f2Q4@g01LES4mg01LeS4nO2Q1YQ!s6$MEf0f2O2Q4nO3dg01N1!w7%f1O3O4S4oi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#3z$8i294__x!}2%9!}l&!#6a&f0!xG&p!-/,-Q4p!#6;%S4q!#Ob%@f1!--O/1Q!-0/&S4r!|1-8!s+$9f0f5p+02Sf3O3S4si2:7__arith!ts$:i2;7__sat34!s7$;i2<!s7&5!s7$<i2=3Hx0!s3$=Q!~o$Q4IQ4JQ4LQ4Mp-0p-0!uF&4N!},$Q!}5&Q4RQ!|c&Q4T!xR9!|E;NPS4t!sB7f4O6S4uQ4hO7S4vQ!zG&g0!~%$w!t4N!z6B!z0+fO3!zn2!tg95O6S4xO7O6O8Q4lQ4o!y@%!y4%!y'%!x{%!xs%i2>4__p!y7%>i2?4__p!y7%?!vu01?f2Q4qO2S4y!yJ,1!y3$f2O2f4O2g01OXS4z!-2Z3!xx&!s+$>!s+$?f0Q1Af!#sV&S!#SB$4{!#7u%!s;'oO2f5O2S4|!yZ,!uB%:!yA%!y6%!y/{!xH+Q!xCx!#3M$RO2!xK4!x0$S4}!x3I!x'%!w{6!wq2R!wq,Q!wl'S4~!woRSO2S50O2S51Q!w^~!w^~!w^IV!w^<52!w^qV!w^753!w^RXO2S54O2S55!w^IO5i2@2Hx!to$@!s+$0!wl/!wc8Q!#F$&56!wmD!w4@jQ4bg01P5!s4$!w9%pO2Q19O3S57!#>+&58!xZ,!t5W`!x0$^!su+9Q!#>t_!su%a!#>tHaQ4eQ!uA+O7O8!yNC!u|$!#<|&KO2Q1rO2S5:!#EZ$!w>%;!yR'oQ1Bf2!#=L$5<!#F|$5<!sY$!#F~0!yY%f0p+0!#VK$<p+02=O3S5=!y35!xqC!xgE!wz/!v?@gQ4b!v?-!v;F!v%&B!|H&oO2!#et%!#Hl0!uc0O2S5>!u^6!so%2kQ43!sh&eO9Q2jQ2lQ3~p!#ov$jQ2nQ3}Q!#RR0!#fb0p!$9C$!#RW3PO2S5?!#RW/5?Q42Q1^O1S5@!#RR/Q!#RM4!sf$A!xd%B!#Bp'5AQ5@O2S5CO2S5D!#Bs$!sF12!-I1%S5EQ4:Q5BQ5D!sI2!#NZ,2XO1S5FO2S5GO2Q4=Q5BO1Q!#R><!#Qq$Q4AQ5CQ5GQ!#Q]^4C!uG$A!#Og%5AO2Q5@Q5FQ4DQ!#PlK!#_?$X!sk&!uu$<S5H!#PT,5IQ5E!{A31!#D]l!#9RPPO2O3S5J!#9U/S5K!#KML5J!sr&2XO2S5LO3S5M!so+NO7!}9,k!#:LH!w1'!#J-,!z?$O!z?%P!yT,O!yw&S5QO2Q!#Ij6Q4s!}#5!s+$=Q!wP4!#I5wQ5KQ4u!u}/!#>hPx!wQG5J!#8&+6S5R!#>Ua1?Q5P!#Mq$?f4!#Mv-!wO$SO2!#>_/T!#>_D!#Gq,M!#Gq%5U!#>v&Q4{!x7&!#CKF!w}~!w}/4uQ5NO7S5V!x$,!#G,b1?f2Q5QO2S5WQ!#FnE51Q1@Q4{!vN%X!v<~!v<<!uu-!#EDc5WQ!#D{E55Q!uaHO5!t1$!#D^I!#>kP!sH:!#C:f!}a+!sSA5J!#C:W5:Q!#Bv4!}k$Y!#Bv%Y!#Bv;Q!#Bc~!#BcD5M!#Bc\5SQ2X!#B\5Q!#BN>mQ5@!#BN1pQ3|!#B@1!$%L0p!$^c$!#B@3uO2S5Z!#B@0ZQ!#B8D!s^$[!#:w$\!#:w+[!#B8%]O2S5^!#B8%!sF0!#B8+_Q4:Q5\Q5^!sI2!#B$$`!#B$%\O!#B$I]Q5`!#B$c[Q5[!#B$&[!#B$'!#A?0aQ5_!#A?~!#A?Ou!#A?$b!#A?1c!#A?MbQ!#A4$d!sd+e!#A4h!y;$f!y;%g!xP,f!#A4'h!#A4V!wE3!#A4yc!#A40!#@&ggf2O2Q!#?^E!#?J,!#?f'!vl$i!#?WN!vH~!vH-4uQ5eO7S5j!#?WrhO2S5k!#?WL5i!#?W$l!v<~!v<<!uu-!#?Wdk!#?WJl!#?W~!#?W~!#?WEb!#?WHb!#?Wl!|q$m!#?W%m!#?W~!#?W_d!#[<buO2!#?^Uo!#?^4qQ3{p!$MU$jQ2sQ3z!#?l1!$A:0p!%6]$!#?l3SO2S5n!#?l0n!#?lE!s^$!#`d%p!#9W+!tw%S5qO2S5!-vi%!sF1!#?l+sQ4:Q5pQ5r!sI2!#?l$t!#?l%pO!#?lIqQ5t!#?lcoQ5o!#?l&o!#?l9uQ5s!#?l~!#?lOS!#?l$v!#?l1w!#?lMv!#?l%x!sd+y!#?lh!y;$z!y;%{!xP,z!#?l'|!#?lV!wE3!#?lywQ4uO7S5}!#?op{f!up$~!#?rQ50!vS'60!#<RG!vDr!u}-!#\|wv!#\|-61!#=\b~!#\u3SO2S62!#\u063!#\uOR!#\u%64Q!wK~!wK>!#D5=!}h/!#A;c!#D2$|O2!#ABI1@Q50f5!#GBG!#AI~!#AI~v!#AIHv!#AIl!zp$5!#AI$65!#AI~!#AI_x!#AI\6!#ABVr!#AB4uQ3y!#A41!$Zp0p!%]q$!#A43yO2S66!#A4/66!#A4E!s^$7f1O2S68!#:w'67!#A4$69O2S6:!#A4$!sF1!#A4'6;Q4:Q68Q6:!sI25FO2S6<!#A4$68O!#A4H69Q6<!#A4b67Q67!#A4%67!#A486=Q6;!#A4~!#A4OyO2O3S6>!#A406?!#A4L6>!#A4$6@!sd+A!#A4h!y;$B!y;%C!xP,B!#=_'D!#A4U!wE4!#9Ix6?!#A4$6E!#A4o6Cf!up$F!#Z$Z!vr$G!v`+H!#<tF!vQs!v2-!#@7c6FQ!#?kE64Q!ua~!ua>!#?W<!|30!#?Wh!{v$!#?WK6G!#?W~!#?W~!#?WH6>!#?WG6>!#?Wl!|k$I!#?W%I!#?W~!#?W^6@!#Yzby!#YzWt!#?^4wQ3x!#?^1!$rx0p!&+g$!#?^3{O2S6J!#?^0JQ!$a@1!#?^5!s^$K!#9I$L!#9I+K!$a;$6MO2S6N!#?^%!sF0!$a;'6OQ4:Q6LQ6N!sI24;O2S6P!#?^%LO!#?^IMQ6P!#?^cK!tO$!#?^$K!$_T&Q!$^I/6QQ6O!#?^~!#?^O{!#?^$R!#?^1S!#?^MRQ4fO3S6T!sd+U!#?^h!y;$V!y;%W!xP,V!$Ws&6X!#?^V!wE3!#?^yS!#?^%Y!#?^pW!#?^$Z!#?^Z!vr$[!v`+\!#<{G!vQr!v2-!#?^dZ!#?^J!ua~!ua=!#?^=U!#?^tX!#?^O[!#?^~!#?^~!#?^IR!#?^HR!#?^l!|k$]!#?^%]!#?^~!#?^_T!#?^b{O!$Np9!#?^?v!$Nb4yQ3w!#?^1!%3$0p!&T}$!#?^3}O2S6^!#?^0^!#?^E!s^$_!#9I$`!#9I+_!#?^%aO2S6b!#?^%!sF0!#?^+cQ4:Q6`Q6b!sI2!#?^$d!#?^%`O!#?^IaQ6d!#?^c_!tO$!#?^$_!#?^9eQ6c!#?^~!#?^O}!#?^$f!#?^1g!#?^Mf!#?^%h!sd+i!#?^h!y;$j!y;%k!xP,j!#;|'l!#?^V!wE3!#?^yg!#?^%m!#?^pk!#?^$n!#?^Z!vr$o!v`+p!#<{G!vQr!v2-!#?^dn!#?^J!ua~!ua=!#?^=i!#?^tl!#?^Oo!#?^~!#?^~!#?^If!#?^Hf!#?^l!|k$!%/a%6q!#?^~!#?^_h!#?^b}!#?^Wx!#?^4{Q3v!#?^1!%K00p!&~K$!#?^220O2S6r!#?^0r!#?^D!s^%s!#9I$t!#9I+s!#?^%uO2S6v!#?^%!sF0!#?^+wQ4:Q6tQ6v!sI2!#?^$x!#?^%tO!#?^IuQ6x!#?^cs!tO$!#?^$s!#?^9yQ6w!#?^~!#?^N20!#?^$z!#?^1{!#?^Mz!#?^%|!sd+}!#?^g!y;%~!y;$70!xP,~!#;|&71!#?^V!wE3!#?^y{!#?^$72!#?^o70f!up$3!#?^Y!vr$74!v`+5!#<{G!vQr!v2-!#?^c73!#?^I!ua~!ua>!#?^=}!#?^s!{v$!#?^K74!#?^~!#?^~!#?^Iz!#?^Hz!#?^k!|k%6!#?^$76!#?^~!#?^_|!#?^a!,O^$!#?^Sz!#?^4|Q3up!%sE$jQ2}Q3tp+02>!s4$~Q3sp!%ub$jQ30Q3rp!%ws$jQ31Q3qp!%yO$jQ33Q3p!#@L0!%aa1fyQ1!#Y%3XO2S77!#@I/77!#Y%E!s^$8!#:4$9!#:4'78!#@I$7:O2S7;!#@I$!sF1!#@I'7<Q4:Q79Q7;!sI24;O2S7=!#@I$79O!#@IH7:Q7=!#@Ib78!tO$@Q1<Q78!#@I87>Q7<!#Y%~!#Y%OXO2O3S7?!#@I07@!#@IL7?!#@I$7A!~\+!#X~f!y8$!$2>$7!$2>+7B!xp+!#@CS!w?4!#:5x7@!#@C%D!#@Cp!$2;$7E!$LIR!#@6+F!#=SF!vDs!u}-!#@6dE!#@6J!ua~!uaH!$O+v7?!#<M+6S7G!vke!$O+2!}&$HO!$O+/7I!w7D!#8#'!/@E$f5O2S7J!wKI!#AN~!#AN}!wR+!sSA7?!#Z-l!wc$K!#AN%K!#AN~!#AN^7A!#AN\7H!#AGT32!#AG335Q3o!#@Y1!%zd0fuQ1!#Y|37O2S7L!#@Y0L!$KtD!s^%M!#:G$N!#:G+M!$Kt$7OO2S7P!#@Y%!sF0!$Kt'7QQ4:Q7NQ7P!sI25FO2S7R!#@Y%NO!#@YIOQ7R!#@YcMQ7!%j[&7M!$Kt87SQ7Q!#Y|~!#Y|O7!#@Y$T!#@Y1U!#@YMT!$Kt$7V!#@Yn!y8%W!y8%X!xM,W!xp+!#@YT!w?3!#@YyU!#@Y%!$36p7X!#@Y$!$36Z!&GA$!$Kk$7[!#>$G!vNr7!$33m7!$33J!ua~!uaI!#?YdZQ!#?5E7J!uaI!#>y~!#>y~T!#>yHT!#YIl7O2S7\!#>y%\!#>y~!#>y_V!#YIb7!$KAV34!$KA337Q3n!#?$1!&:60fqQ1!#?$3:O2S7]!#?$0]!#?$E!s^$^!#8n$_!#8n+^!#?$%`O2S7a!#?$%!sF0!#?$+bQ4:Q7_Q7a!sI2!#?$$c!#?$%_O!#?$I`Q7c!#?$c^Q7^!#?$&^!#?$9dQ7b!#?$~!#?$O:!#?$$e!#?$1f!#?$Me!#?$%g!#?$o!y8$h!y8%i!xM,h!#?$]!w?3!#?$yf!#?$%j!#?$pi!#?$$k!#?$Z:!#?$,!%;\G!vNs!v/-!#?$dk!#?$J!ua~!uaH!#?$dk!#?$J!%>?~!%>?~!%>?E7e!#?$He!#?$l:O2S7!%>?%7!%>?~!%>?_7!%rUb!~v+!#?$P6!#?$49Q3m!#?$1!&Q`0fmQ1!#?$3<O2S7!%>-07!%>-E!s^%!%>-$7!%=C+7!%>-%7qO2S7!%>-%!sF1!#?$+sQ4:Q7pQ7r!sI2!#?$$!%>-%7!%>-J7qQ7!%>-c7oQ7!%>-&7!%>-97uQ7!%>-~!%>-O2<!#?$$!%>-17!%>-M7!%>-%7x!#?$o!y8$y!y8%z!xM,y!#?$]!w?3!#?$y!%>$%7{!#?$pz!#?$$|!#?$Z<!#?$,}!#<EG!vNr!v/-!#?$d|!#?$J!ua~!uaH!#?$d|!#?$J}!#?$~!#?$~!#?$E!%;vH7!%;vl!#4/$~!#?$%~!#?$~!#?$_x!#?$b<!#?$W8!#?$4;Q3l!#?$1!&i20fiQ1!#?$3>O2S80!#?$/80!#?$E!s^$1f1O2S82!#8n'81!#?$$83O2S84!#?$$!sF1!#?$'85Q4:Q82Q84!sI25FO2S86!#?$$82O!#?$H83Q86!#?$b81Q81!#?$%81!#?$887Q85!#?$~!#?$O>O2O3S88!#?$089!#?$L88!#?$$8:!#?$o!y8$;!y8%<!xM,;!#?$\!w?4!#?$x89!#?$$8=!#?$o8<f!{]$>!#?$Z>!#?$+8?!#<EF!vNs!v/-!#?$c8>!#?$I!ua~!uaI!#?$c8>!#?$I!uaH!#?$~!#?$}88!#?$G88!#?$l>O2S8@!#?$$8@!#?$~!#?$^8:!#?$b>!#?$W:!#?$4>Q3k!#?$1<Q1nQ3=feQ1!#>y3@O2S8A!#>y0A!$a}E!s^$!$BH$8!$BH+8B!$HZ$8DO2S8E!#>y%!sF0!$HZ'8FQ4:Q8CQ8E!sI24;O2S8!&Is%8CO!#>yIDQ8!&Isc8!tO%!#>y$B!$HZ88HQ8F!#>y~!#>yO@!#>y$I!#>y1J!#>yMI!$HZ$8K!#>yo!y8$L!y8%M!xM,L!$HZ\!w?4!#>yyJ!#>y%N!#>ypM!#>y$O!#>yZ!~H$!$Hd$8P!#<>G!vNr!v/-!#>ydO!#>yJ!ua~!uaH!#>ydO!#>yJP!#>y~!#>y~!#>yEI!#>yHI!#>yl@O2S8Q!#>y%Q!#>y~!#>y_K!#>yb!~v'!#>yP<!$G%4AQ3j!#>y1?Q1nQ3@faQ1!#>y3GO2S8R!#>y0R!#>yE!s^$S!#8g$T!#8g+S!#>y%UO2S8V!#>y%!sF0!#>y+WQ4:Q8TQ8V!sI2!#>y$X!#>y%TO!#>yIUQ8X!#>ycS!tO$!#>y$S!#>y9YQ8W!#>y~!#>yOG!#>y$Z!#>y1[!#>yMZ!#>y%\!#>yo!y8$]!y8%^!xM,]!#>y]!w?3!#>yy[!#>y%_!#>yp^!#>y$`!#>yZG!#>y,a!#<>G!vNr!v/-!#>yd`!#>yJ!ua~!uaH!#>yd`!#>yJa!#>y~!#>y~!#>yEZ!#>yHZ!#>ylGO2S8b!#>y%b!#>y~!#>y_\!#>ybG!#>yW?!#>y4CQ3i!#>y1!'V|0f!'B/$!#?$0IO2S8c!#?$0c!#nvE!s^$d!#8n$e!#8n+d!#nv%fO2S8g!#?$%!sF0!#nv+hQ4:Q8eQ8g!sI2!#nv$i!#?$%eO!#?$IfQ8i!#?$cdQ8d!#?$&d!#nv9jQ8h!#?$~!#?$OI!#?$$k!#?$1l!#?$Mk!#nv%m!#?$o!y8$n!y8%o!xM,n!#nv]!w?3!#?$yl!#?$%p!#?$po!#?$$q!#?$ZI!#nv,r!#<EG!vNr!v/-!#?$dq!#?$J!ua~!uaH!#?$dq!#?$Jr!#?$~!#?$~!#?$Ek!#?$Hk!#?$lIO2S8s!#?$%s!#?$~!#?$_m!#?$bI!#nvWB!#nv4EQ3h!#?$1!'nN0fYQ1!#?$3KO2S8t!#?$0t!#?$E!s^$u!#8n$v!#8n+u!#?$%wO2S8x!#?$%!sF0!#?$+yQ4:Q8vQ8x!sI2!#?$$z!#?$%vO!#?$IwQ8z!#?$cuQ8u!#?$&u!#?$9{Q8y!#?$~!#?$O!'\d$8|!#?$1}!#?$M|!#?$%~!#?$oKO2S90!y8$91!xM+90!#?$]!w?3!#?$y}!#?$$9!%Qvp91f2O2S9!%Qv[K!#?$+94!#<EG!vNr9!%Qsm9!%QsJ!ua~!uaI!#?$c93!#?$I!uaH!#?$~!#?$~|!#?$H|!#?$lKO2S9!&[r%9!&[r~!&[r_8~!#?$bK!#?$WD!#?$4GQ3g!#?$1!+,x0fUQ1!#?$3MO2S9!&[v09!&[vE!s^%!&[v$9!&[3+9!&[v%99O2S9!&[v%!sF1!#?$'9;Q4:Q98Q9:!sI25FO2S9!&[v%9!&[vJ99Q9!&[vc97Q9!&[v&9!&[v99=Q9!&[v~!&[vO2MO2O3S9!&[v19!&[vM9!&[v%9@!#?$o!y8$!'X>$9!'WS+9A!#?$\!w?4!#?$x9!&[p%9C!#?$pB!#?$$D!#?$ZM!#?$,E!#<EF!vNs!v/-!#?$dD!#?$J!ua~!uaH!#?$dD!#?$JE!#?$~!#?$~!#?$D9!&[CH9!&[Cl!#4/$F!#?$%F!#?$~!#?$^9!&[Cb!~v+!#?$PF!#?$4IQ3f!#?$1!+EJ0fQQ1!#?$3OO2S9G!#?$0G!#?$E!s^$H!#8n$I!#8n+H!#?$%JO2S9K!#?$%!sF0!#?$+LQ4:Q9IQ9K!sI2!#?$$M!#?$%IO!#?$IJQ9M!#?$cHQ9H!#?$&H!#?$9NQ9L!#?$~!#?$OO!#?$$O!#?$1P!#?$MO!#?$%Q!#?$o!y8$R!y8%S!xM,R!#?$]!w?3!#?$yP!#?$%T!#?$pS!#?$$U!#?$ZO!#?$,V!#<EG!vNr!v/-!#?$dU!#?$J!ua~!uaH!#?$dU!#?$JV!#?$~!#?$~!#?$EO!#?$HO!#?$lOO2S9W!#?$%W!#?$~!#?$_Q!#?$bO!#?$WH!#?$4KQ3e!#?$1!+\t0f!#;1$!#?$0QO2S9X!#?$0X!#?$E!s^$Y!#8n$Z!#8n+Y!#?$%[O2S9\!#?$%!sF0!#?$+]Q4:Q9ZQ9\!sI2!#?$$^!#?$%ZO!#?$I[Q9^!#?$cYQ9Y!#?$&Y!#?$9_Q9]!#?$~!#?$OQ!#?$$`!#?$1a!#?$M`!#?$%b!#?$o!y8$c!y8%d!xM,c!#?$]!w?3!#?$ya!#?$%e!#?$pd!#?$$f!#?$ZQ!#?$,g!#<EG!vNr!v/-!#?$df!#?$J!ua~!uaH!#?$df!#?$Jg!#?$~!#?$~!#?$E`!#?$H`!#?$lQO2S9h!#?$%h!#?$~!#?$_b!#?$bQ!#?$WJ!#?$4MQ3d!#?$1!+tF0fIQ1!#?$3SO2S9i!#?$0i!#?$E!s^$!&lO$9!&lO+9j!#?$%lO2S9m!#?$%!sF0!#?$+nQ4:Q9kQ9m!sI2!#?$$o!#?$%kO!#?$IlQ9o!#?$cjQ9j!#?$&j!#?$9pQ9n!#?$~!#?$O!'f2$9q!#?$1r!#?$Mq!#?$%s!#?$o!y8$t!y8%u!xM,t!#?$]!w?3!#?$yr!#?$%v!#?$pu!#?$$w!#?$ZS!#?$,x!#<EG!vNr!v/-!#?$dw!#?$J!ua~!uaH!#?$dw!#?$Jx!#?$~!#?$~!#?$Eq!#?$Hq!#?$lSO2S9y!#?$%y!#?$~!#?$_s!#?$bS!#?$WL!#?$4QQ3c!#?$1NQ1nQ3Pf!+V?$!#>y0UO2S9z!#>y0z!$w,E!s^${!#8g$|!#8g+{!$w,$9}O2S9~!#>y%!sF0!$w,':0Q4:Q9|Q9~!sI24;O2S:1!#>y%|O!#>yI}Q:1!#>yc{!tO$!#>y${!$w,8:2Q:0!#>y~!#>yOUO2O3S:!+kc0S:4!#>yL:3!$w,$:5!#>yoUO2S:6!y8$:7!xM+:6!$w,\!w?4!#>yx:4!#>y$:8!#>yo:7f!{]$9!#>yZUO!$w,'::!#<>F!vNs!v/-!#>yc:9!#>yI!ua~!uaI!#>yc:9!#>yI!uaH!#>y~!#>y}:3!#>yG:3!#>ylUO2S:;!#>y$:;!#>y~!#>y^:5!#>yb!~v'!#>yPN!$w,4SQ3b!#>y1!,Js0fAQ1!#?$3[O2S:<!#?$/:<!#V{E!s^$=!#8n$>!#8n+=!#V{$:?O2S:@!#?$$!sF1!#V{':AQ4:Q:>Q:@!sI25FO2S:B!#?$$:>O!#?$H:?Q:B!#?$b:=Q:=!#?$%:=!#V{8:CQ:A!#?$~!#?$O[!#?$$D!#?$1E!#?$MD!#V{$:F!#?$o!y8$G!y8%H!xM,G!#V{\!w?4!#?$yE!#?$%I!#?$pH!#?$$J!#?$Z[!#V{+:K!#<EG!vNr!v/-!#?$dJ!#?$J!ua~!uaH!#?$dJ!#?$JK!#?$~!#?$~!#?$ED!#?$HD!#?$l[O2S:L!#?$%L!#?$~!#?$_F!#?$b[!#V{WR!#V{4UQ3a!#?$1!,bE0f=Q1!#?$3]O2S:M!#?$0M!#?$E!s^$N!#8n$O!#8n+N!#?$%PO2S:Q!#?$%!sF0!#?$+RQ4:Q:OQ:Q!sI2!#?$$S!#?$%!x#$!#?$FPQ:S!#?$cNQ:N!#?$&N!#?$9TQ:R!#?$~!#?$O]!#?$$U!#?$1V!#?$MU!#?$%W!#?$o!y8$X!y8%Y!xM,X!#?$]!w?3!#?$yV!#?$%Z!#?$pY!#?$$[!#?$Z]!#?$,!'xWG!vNs!v/-!#?$d[!#?$J!ua~!uaH!#?$d[!#?$J\!#?$~!#?$~!#?$EU!#?$HU!#?$l]O2S:!'zh%:!'zh~!'zh_:W!#?$b]!#?$WT!#?$4WQ3`!#?$1!,yo0f!#86$!#?$0_O2S:!'ze0:^!#?$E!s^$!'ze$:!'yz+:_!#?$%aO2S:!'ze%!sF1!#?$+cQ4:Q:`Q:b!sI2!#?$$!'ze%:!'zeJ:aQ:!'zec:_Q:!'ze&:_!#?$9eQ:!'ze~!'zeO2_!#?$$!'ze1:!'zeM:f!#?$%h!#?$o!y8$i!y8%j!xM,i!#?$]!w?3!#?$y!'z_%:k!#?$pj!#?$$l!#?$Z_!#?$,m!#<EG!vNr!v/-!#?$dl!#?$J!ua~!uaH!#?$dl!#?$Jm!#?$~!#?$~!#?$E!'z2H:!'z2l!#4/$n!#?$%n!#?$~!#?$_!'z2b!~v+!#?$PV!#?$4[Q3_!#?$1XQ1^Q3Zf5Q1!#>y3aO2S:o!#>y0o!#>yE!s^$p!#8g$q!#8g+p!#>y%rO2S:s!#>y%!sF0!#>y+tQ4:Q:qQ:s!sI2!#>y$u!#>y%qO!#>yIrQ:u!#>ycpQ:p!#>y&p!#>y9vQ:t!#>y~!#>yOa!#>y$w!#>y1x!#>yMw!#>y%y!sd+z!#>|h!y;$!$5<$:!$4Q+:!,[q&S:}!#?#V!wE3!#?#yxQ4!,Ftr:|f2O!,FtZ!vl%~!vZ&!#<>G!vH~!vH-4uQ:zO7S;0!yJ,!,Ftg:}O2S;1!,FtL:~f5O2S;!v<~!v<=!uu-!'z6c;1!'z/I;!'z$~!'z$~!'z$E:w!#?THw!#?TlaO2S;!5?v$Q;3!#?T~!#?T_y!#?Tba!#?TWX!#?T4^Q2!$_W2\Q1^Q3]f!->m$!#?T/1qO2S;4!#?T/;4!#?TD!s^%!-N'$;!-M;+;5!#?T$;7O2S;!-N'%!sF1!#?T';9Q4:Q;6Q;8!sI25FO2S;:!#?T$;6O!#?TH;7Q;:!#?Tb;5Q;!-LD&;5!#?T8;;Q;9!#?T~!#?TN1qO2O3S;<!#?T0;=!#?TL;<!#?T$;!%Bq&S;?!#?Tg!y;%@!y;%A!xP,@!#?T&;B!#?TU!wE4!#<2x;=!#WU$;!%O\p;Af!up$!%O\Z!vr%E!v`+!'vcG!vQs;!%O_m;!%O_J!ua~!ua>!#B@<!|30!+:Vh!{v$!+:VK;E!+:V~!+:V~!+:VH;<!#?TG;<!#?Tk!|k%G!#?T%G!#?T~!#?T^;>!#?Ta1q!#?TW\!#?T/g01PXO4!s$eg01Q4!-j&&p+02Mg01R9S;Hg01RY!vj$EO2S;Ig01S9S;J!s9%!w}$nO4Q;HQ;IQ!s=,MQ1^!s=6P!s=9u!s=9R!s=9S!s=9y!s=9{!to9}!s=820!sT9V!t&9c!s=9f!s=9l!s=9m!tA9X!to97!sk82:!s=9<!s=9>!s=9@!tA9G!s=9I!sk9K!s=9!y#92O!s=9Q!s=9!xh92U!to9[!sT9]!s=9_!s=9a!w{9q!s=%4NQ;IO1O3!s$eQ;H!-fX$SY!/0U%Lp+02JO2S;KO1!sE%Q1sQ3Y!s4,t!s40v!s40w!s40x!s40z!s40|!s40~!s4/21!sB0_!sB02!s403!s404!s4-g01TaQ!u<-25!sR08!s40;!s40=!s40?!s40!/#t1!sB$!wr%!sD5H!sD2J!sp0L!s40N!s40P!s40R!s40T!s4/1BQ!-|Y,!t>%2O2!sR'\!s`0^!s40`!s4/3Z!s/']Q4NQ1<!ywiO5e!/7S%!#80$Q;KQ3YO4ei2A3H33pB012Ai2B3H3!-b?$!-t3%n20010!s#$12!s/&!sF%i2C3H3!-bz$C!sSBCi2D3H3!s3%D!sS+1!sS8Di2E3H!#C2%E!sSBEi2F3H!#Ce%F!sSBFi2G3H!#=-%G!sS'1!sS9Gi2H3H26!s3$H!t$BHi2I3H2!#Co$I!sSBIi2J3H24!s3$J!sSBJi2K3H2!wh%K!sSBKi2L3H2!x0%L!sSBLi2M3H!-{9%M!sSBMi2N3H2!s3%N!vYBNi2O3H1!x0%O!sSBOi2P3H1!x0%P!tUBPi2Q3H1!x0%Q!sSBQi2R3H1!x0%R!sSBRi2S3H1!x0%S!sSBSi2T3H1!x0%T!sSBTi2U3H1!x0%U!sSBUi2V3H1!x0%V!sSBVi2W3H1!x0%W!sSBWi2X3H1!s3%X!sSBXi2Y2H!x/%Y!sRBYi2Z2H!x-%Z!sRBZi2[2H!x,%[!sRB[i2\2H!x+%\!sRB\i2]2H!x'%]!sRB]i2^2H!x&%^!sRB^i2_2H!x%%_!sRB_i2`2H!x$%`!sRB`i2a2H!x#%a!sRBai2b2H!s2%b!sRBbi2c1H!s1$c!sQ=i2d2S!sL%di2e2S!sc%ei2f2CW!s2$fi2g3Cw!/,G$gi2h3Cwh!s3$hi2i3Cws!s3$ii2j3Cwb!s3$ji2k3Chd!s3$ki2l3Cm!s3%li2m2AG!s2$!/-M$ci2n2!t,&ni2o2!t+&oi2p2!t'&pi2q2!su&qi2r2!st&ri2s1!sI%si2t2W'!s2$ti2u1!u4%ui2v2pv!s2$vi2w1S!s1$wi2x2m!sT%!-jw$2o").
Qed.

(* ===================================================================== *)
(** ** the model's updatewindow after the grant (UWK) on the bytes: H_uwrunU.uw_out *)
(* ===================================================================== *)
Lemma arr_get_of_list' : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 0 + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? zlength l) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. rewrite Z.sub_0_r. reflexivity.
Qed.

(** UWK (InflateIeqApi) as a pure function: [uwk_body] after the wsize = 0 initialisation *)
Definition uwk_body (src : arr) (e copy : Z) (s : inflate_state) : inflate_state :=
  if is_wsize s <=? copy then
    iset_whave (iset_wnext (iset_window s (arr_blit (is_window s) 0 src (e - is_wsize s) (is_wsize s))) 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (e - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      iset_whave (iset_wnext (iset_window s (arr_blit (is_window s) 0 src (e - copy) copy)) copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s.
Definition uwk_res (src : arr) (e copy : Z) (s : inflate_state) : inflate_state :=
  uwk_body src e copy (if is_wsize s =? 0 then UWnorm s else s).

Lemma UWK_res : forall {St : Type} src e copy s (st : St), UWK src e copy (Some s) st = Prog.MRet (Some (uwk_res src e copy s), st).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiSetdictKit ()) [] "##QIp%1p%2p'2p200g01Ukg002]S10Q10g003;S11f4g01W:g00M_S12g01LES13Q11g01WWS14Q12f1O1g00@<S15O2g01X4S16f1O1f1n010!s#$20000O1f2O2Q13Q13g00:@S17g01YMS18g01RYS19g002;S1:Q11O1f7O2S1;O1S1<!sZ$1ZZS1=f8Q!sG&O2S1>f0g01[hS1?f7!s?'g01]8S1@!ty%3?S1Ag014[S1Bg01]ZS1C!tV$1Q!u:%3O1Q15O2Q16f3O1f3!u01S1Dg01_7S1E!v=$1`KS1FQ1DO1S1GQ15f6g01afS1Hf5Q12!s@&IO2Q1IO6O2S1J!t-$S1K!sE$JO1O2O2O3!tT$>g01bCS1LQ14g01baS1MQ1Hf4!sD$0g01d3S1Nf4Q!s>$Q1Ig00PSS1O!t7&PO2O1S1QO2f4Q1Q!u33R!sE%S!tQ$O1S1TQ!vK/Q!vF$Q1AQ1BQ1C!s%$DQ!ua$Q1GQ1Pf6Q1Hf5f4O2Q1R!uF%U!sG'FQ1U!v\$!sL&Q1SO2Q1S!sM%V!s5$S1W!um$V!um,!tN6!wV%Ng00O9S1X!wg-O!th$UQ1Mg008GS1Y!s:$!tF$!uS$O2S1ZO1!t3$Z!s5%[!sZ$Z!xE&Z!v2-101S1\O1S1]!sW$\O1O2!uu$\!w#$YQ1]!s~+Q1\!sa3^O2O3!s;1!s41f2!z@$dPS1_Q1;g01S9S1`!uf'f7!uh/f0!tI$KQ!yE%!uj%T!s:$!vS%U!uF%aQ1^!tC?O2f2O4O2O3!{w$:\S1bQ18Q19!tF+!wX$cO1S1dQ1_Q1cQ!tc-6!xu4!|--2!|--2O1f2!yy3e!x}-eO1S1fQ15f5!{+&2!s;&gO2Q1gO6O2!st&gO2O2f1!u-$2Q!{g$!{J%f!|$%0Q1Nf3!{]'g!xd$!sp$h!{/%iO2f3Q1i!t]3j!sE%k!{X+l!#3}$Q17!v228O2S1mO!wS%=f!s?+O2f0Q1?!#3r+!|47!v@-4!v@-4O1f4!ta3n!v@-nO1!uA$nO1S1of7Q1Hf6f5!xn&!uk$5!uk'2!sU&o!u?%pO2f5Q1p!t,3q!|~%r!t4-r!}M%!t+%!vu&5Q1q!so%sO2Q1s!s\%tQ1sO2S1u!t=$t!}\/8!}\:Q!}W6r!|M'O!tK&q!}R'v!}R&vO1S1wO2!sU$v!#5i%xQ1v!|r3yO1S1z!sZ$y!}U+y!t-'z!t%+Q1y!sa3{!}U5!#8-$_Q1m!{X/8!}=6!ux%r!t%%{!|p43!|p'Q1bQ1<!sz$;Q!~97a!}F+2Q1[!z<;9O2S1|O1S1}Q1?!z<,!w3;f0!vX$!}V45!z<-5O1f5!y53~!y--~!z<&~O1S20f8Q1Hf7f6!z</6!z<-~O1Q20!yK$21O2f6Q2!#=o1S22!y^$23!xo,23O1Q22!xo&24!xZ%25Q24!ww226O1S27Q12Q26!xZ'2!tP%YQ27!sl+Q26!wW3S28f4O4!wN$|!wN/9Q!s@%!wt'!va%x!zE&x!t5%!wZ9:O2S29O1S2:Q1?f:!wZ7!yD&!wQ76!wQ-6O1f6!vJ3;!wQ,2;!wQ%2;O1S2<f9Q1Hf8f7!wQ/7!wQ,!sU$2<!wQ%=O2f7Q2=!t,3>!wQ%?!wQ-?O1Q2>!wQ'@!wQ&A!sH'XQ2A!sH-Q2A!w,5Bf5!w,%29!w,/:Q!s@%!{{-}!wS7!#6:'25!tD-5!y9-O2!wu&2!slC25!sR,i201bn0112001!t|%pB212!x`+vO1Q!#3w$!x['!xDD2@!tq-@!v70@!v75C!v7<C!v7Q4!tD-4!v7Y4!sR,!v27!s:K!{y$d!v1$=!#C++O2Q1lQ1?f6!vY3!#;X-!#>F'fQ1h!#>>%f3O2Q1j!zV%D!{d-D!#:?$!#>d&kO2Q1k!sM%E!s5$S2F!{^$E!#:0-6!#5{B!#:0+2D!{l-!t<$j!{l'G!~i%2G!uP%BQ2G!}m%2G!#4N2HO1S2I!sT$H!#4N'H!#4N&I!s{+Q2H!sa3J!#:&51!#:&%!#B\8!u7%l!t2$!us%D!t&%J!#:'3!#Am$3e!x2<!#5,/!~R$KO1g01e]f5f4f3f2!tD%f1O2f0O6!{,$K!te/5!sG%g01g3!sX%!tD%f0!tJ&i212stpB0121i221s!s1$2i234copy!s4$3i241e!s1$4i253src!s3$5i262S!sc%6o").
Qed.

(** uw_out after the initialisation *)
Definition uw_out' (ws wh wn copy : Z) (bs dcb : list byte) : Z * Z * list byte :=
  if ws <=? copy then (ws, 0, skipn (Z.to_nat (copy - ws)) dcb)
  else if copy <=? ws - wn then ((if wh <? ws then wh + copy else wh), (if wn + copy =? ws then 0 else wn + copy),
                                lblit bs (Z.to_nat wn) dcb)
  else (ws, copy - (ws - wn), lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (ws - wn)) dcb)) 0 (skipn (Z.to_nat (ws - wn)) dcb)).

Lemma uw_out_eq : forall wbits wsize whave wnext copy bs dcb,
  uw_out wbits wsize whave wnext copy bs dcb
  = uw_out' (2 ^ wbits) (if wsize =? 0 then 0 else whave) (if wsize =? 0 then 0 else wnext) copy bs dcb.
Proof. reflexivity. Qed.

Lemma nth_lblit : forall (bs src : list byte) o j d, (o + length src <= length bs)%nat ->
  nth j (lblit bs o src) d =
  if (j <? o)%nat then nth j bs d else if (j <? o + length src)%nat then nth (j - o) src d else nth j bs d.
Proof.
  intros bs src o j d L. unfold lblit.
  destruct (Nat.ltb_spec j o) as [J1|J1].
  - rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn. destruct (Nat.ltb_spec j o); [reflexivity| lia].
  - rewrite app_nth2 by (rewrite length_firstn; lia). rewrite length_firstn. replace (Nat.min o (length bs)) with o by lia.
    destruct (Nat.ltb_spec j (o + length src)) as [J2|J2].
    + rewrite app_nth1 by lia. reflexivity.
    + rewrite app_nth2 by lia. rewrite nth_skipn. f_equal. lia.
Qed.

Lemma nth_win_bytes : forall n f j d, (j < Z.to_nat n)%nat -> nth j (win_bytes n f) d = Z_to_bv 8 (f (Z.of_nat j)).
Proof.
  intros n f j d H. apply nth_error_nth. unfold win_bytes. rewrite nth_error_map, nth_error_seq.
  replace (j <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.

Lemma nth_to_bytes : forall (l : list Z) j, (j < length l)%nat -> nth j (to_bytes l) (Z_to_bv 8 0) = Z_to_bv 8 (nth j l 0).
Proof.
  intros l. induction l as [|x l IH]; intros j H; [cbn in H; lia|].
  destruct j as [|j]; [reflexivity|]. cbn [to_bytes map nth]. apply IH. cbn in H. lia.
Qed.

Lemma bv8_small : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof. intros v H. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

Ltac isred := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
  is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
  iset_mode iset_havedict iset_wsize iset_whave iset_wnext iset_window iset_window_blk].

(** the window after uwk_body is uw_out''s bytes; the counters are uw_out''s *)
Lemma uw_corr_body : forall (s : inflate_state) (dc : list Z) (n wh' wn' : Z) (bs' : list byte),
  is_wsize s = n -> 1 <= n <= 8388608 -> arr_len (is_window s) = n ->
  0 <= is_whave s <= n -> 0 <= is_wnext s <= n ->
  zlength dc < 2^31 -> Forall (fun b => 0 <= b < 256) dc ->
  (forall i, 0 <= i < n -> 0 <= arr_get (is_window s) i < 256) ->
  uw_out' n (is_whave s) (is_wnext s) (zlength dc) (win_bytes n (arr_get (is_window s))) (to_bytes dc) = (wh', wn', bs') ->
  exists A', uwk_body (arr_of_list dc) (zlength dc) (zlength dc) s = iset_window (iset_whave (iset_wnext s wn') wh') A'
             /\ arr_len A' = n /\ length bs' = Z.to_nat n
             /\ (forall i, 0 <= i < n -> arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0))).
Proof.
  intros s dc n wh' wn' bs' WS N AL WH WN DL DB WR OUT.
  dstate1 s. cbn [is_wsize is_whave is_wnext is_window] in *. subst f_wsize.
  set (c := zlength dc) in *.
  assert (C0 : 0 <= c) by (unfold c, zlength; lia).
  set (bs := win_bytes n (arr_get f_window)) in *.
  assert (LBS : length bs = Z.to_nat n) by apply win_bytes_length.
  assert (LDC : length (to_bytes dc) = Z.to_nat c) by (unfold to_bytes, c, zlength; rewrite length_map; lia).
  assert (NB : forall j, (j < Z.to_nat n)%nat -> bv_unsigned (nth j bs (Z_to_bv 8 0)) = arr_get f_window (Z.of_nat j)).
  { intros j Hj. subst bs. rewrite nth_win_bytes by exact Hj. apply bv8_small. apply WR. lia. }
  assert (ND : forall j, (j < Z.to_nat c)%nat -> bv_unsigned (nth j (to_bytes dc) (Z_to_bv 8 0)) = nth j dc 0).
  { intros j Hj. rewrite nth_to_bytes by (unfold c, zlength in Hj; lia). apply bv8_small.
    apply (proj1 (Forall_forall _ _) DB). apply nth_In. unfold c, zlength in Hj. lia. }
  assert (ARR : forall j, 0 <= j < c -> arr_get (arr_of_list dc) j = nth (Z.to_nat j) dc 0) by (intros; apply arr_get_of_list'; lia).
  assert (INB : forall j, 0 <= j < n -> arr_inb f_window j = true)
    by (intros j Hj; unfold arr_inb; rewrite AL; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  unfold uw_out' in OUT. unfold uwk_body. cbn [is_wsize is_whave is_wnext is_window iset_window iset_wnext iset_whave].
  destruct (Z.leb_spec n c) as [FC|PC].
  - (* the full copy *)
    injection OUT as <- <- <-.
    exists (arr_blit f_window 0 (arr_of_list dc) (c - n) n).
    split; [reflexivity|]. split; [rewrite arr_len_blit; exact AL|].
    split; [rewrite length_skipn; lia|].
    intros i Hi. rewrite arr_get_blit, INB by lia.
    replace ((0 <=? i) && (i <? 0 + Z.max 0 n) && true) with true
      by (symmetry; rewrite andb_true_r; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    rewrite ARR by lia. rewrite nth_skipn, ND by lia. f_equal. lia.
  - assert (WD : wrap32 (n - f_wnext) = n - f_wnext) by (apply wrap32_id; lia). rewrite WD.
    set (d := if c <? n - f_wnext then c else n - f_wnext).
    assert (Ed : d = Z.min c (n - f_wnext)) by (subst d; destruct (Z.ltb_spec c (n - f_wnext)); lia).
    assert (WC2 : wrap32 (c - d) = c - d) by (apply wrap32_id; lia). rewrite WC2.
    destruct (Z.leb_spec c (n - f_wnext)) as [DN|MR].
    + (* one copy at wnext *)
      injection OUT as <- <- <-.
      assert (Ed' : d = c) by lia. rewrite Ed'. rewrite Z.sub_diag. cbn [Z.eqb negb].
      assert (WN2 : wrap32 (f_wnext + c) = f_wnext + c) by (apply wrap32_id; lia). rewrite WN2.
      cbn [is_wnext is_wsize is_whave iset_wnext iset_window].
      assert (WH2 : wrap32 (f_whave + c) = f_whave + c) by (apply wrap32_id; lia).
      exists (arr_blit f_window f_wnext (arr_of_list dc) 0 c).
      split.
      * destruct (f_wnext + c =? n); isred; destruct (f_whave <? n); rewrite ?WH2; reflexivity.
      * split; [rewrite arr_len_blit; exact AL|].
        split; [rewrite lblit_length; [exact LBS| lia]|].
        intros i Hi. rewrite arr_get_blit, INB by lia. rewrite nth_lblit by lia.
        destruct (Z.leb_spec f_wnext i) as [I1|I1]; destruct (Z.ltb_spec i (f_wnext + Z.max 0 c)) as [I2|I2]; cbn [andb].
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (to_bytes dc))%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ARR by lia. rewrite ND by lia. f_equal. lia.
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (to_bytes dc))%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           rewrite NB by lia. f_equal. lia.
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite NB by lia. f_equal. lia.
        -- lia.
    + (* the rest at 0 *)
      injection OUT as <- <- <-.
      assert (Ed' : d = n - f_wnext) by lia. rewrite Ed'.
      replace (c - (n - f_wnext) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      cbn [is_wnext is_wsize is_whave is_window iset_wnext iset_window iset_whave].
      set (B1 := arr_blit f_window f_wnext (arr_of_list dc) (c - c) (n - f_wnext)).
      exists (arr_blit B1 0 (arr_of_list dc) (c - (c - (n - f_wnext))) (c - (n - f_wnext))).
      split; [reflexivity|]. split; [unfold B1; rewrite !arr_len_blit; exact AL|].
      assert (L1 : length (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc)) = Z.to_nat (n - f_wnext)) by (rewrite length_firstn; lia).
      assert (L2 : length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)) = Z.to_nat (c - (n - f_wnext))) by (rewrite length_skipn; lia).
      assert (LB1 : length (lblit bs (Z.to_nat f_wnext) (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc))) = Z.to_nat n)
        by (rewrite lblit_length; lia).
      split; [rewrite lblit_length; lia|].
      assert (INB1 : forall j, 0 <= j < n -> arr_inb B1 j = true)
        by (intros j Hj; unfold arr_inb; subst B1; rewrite arr_len_blit, AL; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      intros i Hi. rewrite arr_get_blit, INB1 by lia. rewrite nth_lblit by lia.
      destruct (Z.ltb_spec i (c - (n - f_wnext))) as [J1|J1].
      * replace ((0 <=? i) && (i <? 0 + Z.max 0 (c - (n - f_wnext))) && true) with true
          by (symmetry; rewrite andb_true_r; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
        replace (Z.to_nat i <? 0)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
        replace (Z.to_nat i <? 0 + length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with true
          by (symmetry; apply Nat.ltb_lt; lia).
        rewrite ARR by lia. rewrite Nat.sub_0_r, nth_skipn, ND by lia. f_equal. lia.
      * replace ((0 <=? i) && (i <? 0 + Z.max 0 (c - (n - f_wnext))) && true) with false
          by (symmetry; rewrite andb_true_r; apply andb_false_intro2; apply Z.ltb_ge; lia).
        replace (Z.to_nat i <? 0)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
        replace (Z.to_nat i <? 0 + length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with false
          by (symmetry; apply Nat.ltb_ge; lia).
        subst B1. rewrite arr_get_blit, INB by lia. rewrite nth_lblit by lia.
        destruct (Z.leb_spec f_wnext i) as [I1|I1].
        -- replace (i <? f_wnext + Z.max 0 (n - f_wnext)) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
           replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with true
             by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ARR by lia. rewrite nth_firstn.
           replace (Z.to_nat i - Z.to_nat f_wnext <? Z.to_nat (n - f_wnext))%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ND by lia. f_equal. lia.
        -- cbn [andb].
           replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite NB by lia. f_equal. lia.
Qed.
