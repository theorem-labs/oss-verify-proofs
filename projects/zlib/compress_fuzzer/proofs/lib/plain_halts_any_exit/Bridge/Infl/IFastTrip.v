(** * Bridge.Infl.IFastTrip — pair I16: one trip of [inflate_fast]'s loop, S5 vs RT.

    [ft_trip]: from related states ([frel], [rng]) with room for one match
    ([out + 258 <= N]), a trip of RT's [if_body] that reaches the bottom ([BodyOk]) or ends
    the block ([BodyEob]) is matched by S5's [fast_trip] ([FCont] / [FBreak _ TYPE None]),
    with the states related again, the bit position [Q] advanced by at most 48 and [out] by
    at most 258.  RT's other outcomes ([BodyBad], [BodyFuel]) need no match: the caller
    excludes them.

    Built from the decode levels bottom-up: distance tail (copy), distance base, distance
    leaf/root, length extra bits, length leaf/root. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require InflateState InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base ZBitsIn InflateFast Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelInfl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.Infl Require Import IInv IFastKit.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_IFastTrip () := KReplay.lz_vm "#$57I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit6Bridge4Infl8IFastKit2IF3ffs00!t,y3RIF4IfSt00I47Corelib7Numbers7BinNums1Z00I:!tMw4frel!t'{3rng00C56Stdlib6ZArith6BinInt1Z2le!sB<3addC!w7|5f_outK!w6?2!sD=8positive!sKI1!sKG3!uc}6f_bits!yt,4Init5Logic3and00!v#@1!x->t!x-=powC!ykj8IRelInfl2IS:is_lenbitsC!uG75proj1!ub82eq00!tbw7code_at!uf~code!y8p4IInv3RBa8!u3$enc!z?}7f_l!u7$:!u7s!u3%rng!wAw9!t'$!z$$!u/t4tentK!s}t5tkind02!{f29Datatypes4bool!{lm!uG/sub!|k}opK!uIA1!tJw!yu%val!#5=<sub!thB2C!#<Jw8xr_lview!t,y:fk_view!#5,m!t/15xr_lx!t&y4kent!#6,x6c!~p%!t'x4c_op!t%y5c_val!#FA|6IfBody00!#9=|8if_dolen!t1~tbl_fuel!#?#9x!#I|z2IF5fstep!v_{2IF5!v[$!#4\;3nat!#FO-!sE71K!ut~tep!#7ml!t/11Q!u/~!u/$2!#9vv4TYPE!wX<6option!#>+3!zk%4True!#O?e4Spec8PngModel4Base4Code00!#HN73no!#J3<4landK!#Hj:1!sw88eq_ind_r!y0y6rl_lvl!#F{}if_drop!u5zs!u5~!{D$!u2}7fk!v8~;!t+&_rng!zO<>pow_pos_nonne!sN=:pow!sJ&!#Ct<list02I4!sj&9micromega:ZM!s1';!t#%!u\$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1I!sFA!u`76VarMap1t03!sD@1!sD@!w67!sD,!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!z7E3Op2!spG!y[>!v=$1!t8I!vDG5!sJF3!x;<8B!sJ&!sH6!|0-CZ!sT$Checker_sound!sXA=!sX0!sR6!zx&4find!#Q&<eqbK!#I?~Body01!#bo}if_pu!#N_y2u8C!y~<negb!}[=prod!#Xjq!#?N/ex!#SRy7rl_dist!wy~if_low!z5~!z5&2!t1~!t1&!#k1}@MSG_LIT_LEN_CODE!#C|}i!yc{s!yc&!u1|ext!#F/{6f_hold!#G7|zmask!#OSv3BAD!#ORC1!uO|RMSG_ff_invalid_literal_length_code!#6V;9andb_prop!#:S;6eqb_eq!#Jh|l24!#QH86!#PO$!#S'75False!#uW-!#SH3!#QL89!s_$_in!#zC}!{1'!vq<shiftl!vqy<fk_low_rang!#t$p9!t1$Trip4Trip;ft_len_leaf!#L%J4!#EC=3Pol!#|a>1Z!#F&F4!#WL9x!#FD3!#|6,!#]Sy8fk_!#3|o!|K3r!y~%!#T5{!#pT'!t0x:!t0'!#VHz<!t/'!#xYs!#4o/sl_S!t+}rl_S".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Ltac conjs := repeat match goal with |- _ /\ _ => split end.

Section Trip.
Variables (x : IF.ffx) (c : RIF.IfCtx) (sS : IS.inflate_state) (N : Z).
Hypothesis X : xrel x c sS N.

Lemma ft_refill : forall f s, frel N f s -> rng s ->
  frel N (IF.fpull2_if x f) (RIF.if_refill15 c s) /\ rng (RIF.if_refill15 c s)
  /\ 15 <= RIF.f_bits (RIF.if_refill15 c s) /\ Q (RIF.if_refill15 c s) = Q s
  /\ RIF.f_out (RIF.if_refill15 c s) = RIF.f_out s /\ IF.f_len (IF.fpull2_if x f) = IF.f_len f.
Proof.
  intros f s F R. pose proof (rg_bits _ R) as Rb.
  unfold IF.fpull2_if, RIF.if_refill15. rewrite (fr_bits _ _ _ F).
  destruct (Z.ltb_spec (RIF.f_bits s) 15) as [Hb|Hb].
  - destruct (fk_pull x c sS N f s X F R ltac:(lia)) as (F1 & R1 & B1 & I1 & Q1).
    destruct (fk_pull x c sS N _ _ X F1 R1 ltac:(lia)) as (F2 & R2 & B2 & I2 & Q2).
    conjs; first [exact F2 | exact R2 | lia | reflexivity].
  - conjs; first [exact F | exact R | lia | reflexivity].
Qed.

Lemma ft_load2 : forall e f s, frel N f s -> rng s -> 0 <= e <= 15 ->
  frel N (sd_load2 x e f) (rd_load2 c e s) /\ rng (rd_load2 c e s) /\ e <= RIF.f_bits (rd_load2 c e s)
  /\ Q (rd_load2 c e s) = Q s /\ RIF.f_out (rd_load2 c e s) = RIF.f_out s
  /\ IF.f_dist (sd_load2 x e f) = IF.f_dist f /\ IF.f_len (sd_load2 x e f) = IF.f_len f.
Proof.
  intros e f s F R He. pose proof (rg_bits _ R) as Rb.
  unfold sd_load2, rd_load2. rewrite (fr_bits _ _ _ F).
  destruct (Z.ltb_spec (RIF.f_bits s) e) as [Hb|Hb].
  - destruct (fk_pull x c sS N f s X F R ltac:(lia)) as (F1 & R1 & B1 & I1 & Q1).
    cbv zeta. rewrite (fr_bits _ _ _ F1).
    destruct (Z.ltb_spec (RIF.f_bits (RIF.if_load1 c s)) e) as [Hb1|Hb1].
    + destruct (fk_pull x c sS N _ _ X F1 R1 ltac:(lia)) as (F2 & R2 & B2 & I2 & Q2).
      conjs; first [exact F2 | exact R2 | lia | reflexivity].
    + conjs; first [exact F1 | exact R1 | lia | reflexivity].
  - conjs; first [exact F | exact R | lia | reflexivity].
Qed.

(** The copy: the window branch is BAD on RT's side ([whave = 0]); the direct copy is
    [len] single-byte copies on both sides. *)
Lemma ft_dist_tail : forall len f s D,
  frel N f s -> rng s -> IF.f_dist f = D -> IF.f_len f = len -> 1 <= D <= 32768 -> 0 <= len <= 258 ->
  RIF.f_out s + 258 <= N ->
  match rd_tail c len s D with
  | RIF.BodyOk s' => exists f', sd_tail x f = IF.FCont f' /\ frel N f' s' /\ rng s'
                     /\ Q s' = Q s /\ RIF.f_out s' = RIF.f_out s + len
  | _ => True
  end.
Proof.
  intros len f s D F R HD HL HDr HLr Hout.
  pose proof (rg_out _ R) as Ro. pose proof (xr_Nlt _ _ _ _ X) as HN.
  unfold rd_tail, sd_tail. cbv zeta.
  rewrite (xr_fbeg _ _ _ _ X), (xr_beg _ _ _ _ X), (fr_out _ _ _ F), HD, !Z.sub_0_r.
  rewrite (wrap32_id (RIF.f_out s)) by lia. rewrite (RBa.u32_id (RIF.f_out s)) by lia.
  destruct (Z.ltb_spec (RIF.f_out s) D) as [Hw|Hw].
  - unfold rd_win. cbv zeta. rewrite (xr_whave _ _ _ _ X), (xr_sane _ _ _ _ X).
    rewrite (RBa.u32_id (D - RIF.f_out s)) by lia.
    replace (0 <? D - RIF.f_out s) with true by (symmetry; apply Z.ltb_lt; lia).
    exact I.
  - destruct (Z_lt_le_dec len 3) as [Hl3|Hl3].
    + rewrite fk_copydirect_none by lia. exact I.
    + rewrite fk_copydirect_ok by lia. cbv beta iota.
      eexists. split; [reflexivity|].
      rewrite fk_copy_s5 by (cbn [IF.f_len IF.fset_from]; lia).
      change (IF.f_len (IF.fset_from f ?v)) with (IF.f_len f). rewrite HL.
      destruct (fk_cpn x c (Z.to_nat len) N (IF.fset_from f (IF.FOut (RIF.f_out s - D))) s
                  (RIF.f_out s - D) (fk_set_from N f s _ F) eq_refl ltac:(lia) ltac:(lia))
        as [Fc _].
      pose proof (RIF.if_copyn_out (Z.to_nat len) c s (RIF.SrcOut (RIF.f_out s - D))) as Co.
      pose proof (RIF.if_copyn_in (Z.to_nat len) c s (RIF.SrcOut (RIF.f_out s - D))) as Ci.
      destruct (RIF.if_copyn_bits (Z.to_nat len) c s (RIF.SrcOut (RIF.f_out s - D))) as [Cb Ch].
      destruct R as [Rb Rh Ri _].
      conjs.
      * apply fk_set_len. exact Fc.
      * constructor; [rewrite Cb; exact Rb | rewrite Cb, Ch; exact Rh | rewrite Ci; exact Ri | lia].
      * unfold Q. rewrite Ci, Cb. reflexivity.
      * lia.
Qed.

Lemma ft_dist_base : forall len f s h,
  frel N f s -> rng s -> IF.f_len f = len -> 0 <= len <= 258 -> RIF.f_out s + 258 <= N ->
  dent h -> Z.land (RBa.c_op h) 16 <> 0 ->
  match rd_base c len s h with
  | RIF.BodyOk s' => exists f', sd_base x (RBa.code_enc h) f = IF.FCont f' /\ frel N f' s' /\ rng s'
                     /\ Q s' = Q s + Z.land (RBa.c_op h) 15 /\ RIF.f_out s' = RIF.f_out s + len
  | _ => True end.
Proof.
  intros len f s h F R HL HLr Hout Hd H16.
  destruct Hd as (Hr & Hop0 & Hbase & _). destruct (Hbase H16) as (He13 & Hv1 & Hv2).
  pose proof Hr as (Hro & Hrb & Hrv).
  assert (He0 : 0 <= Z.land (RBa.c_op h) 15) by (apply Z.land_nonneg; lia).
  unfold rd_base, sd_base. cbv zeta.
  rewrite (fk_code_val h Hr), (fk_code_op h Hr).
  set (e := Z.land (RBa.c_op h) 15) in *.
  destruct (ft_load2 e (IF.fset_dist f (RBa.c_val h)) s (fk_set_dist N f s _ F) R ltac:(lia))
    as (F2 & R2 & B2 & Q2 & O2 & D2 & L2).
  cbn [IF.f_dist IF.f_len IF.fset_dist] in D2, L2.
  remember (rd_load2 c e s) as s2 eqn:Es2.
  remember (sd_load2 x e (IF.fset_dist f (RBa.c_val h))) as f2 eqn:Ef2.
  rewrite D2, (fr_hold _ _ _ F2), fk_zmask by lia. rewrite fk_low_wrap32 by lia.
  unfold RIF.if_low.
  pose proof (fk_low_range (RIF.f_hold s2) e ltac:(lia)) as Hlow.
  rewrite (wrap32_id (RBa.c_val h + Z.land (RIF.f_hold s2) (Z.shiftl 1 e - 1))) by lia.
  destruct (fk_drop_rng e s2 R2 ltac:(lia)) as (R3 & B3 & Q3).
  pose proof (ft_dist_tail len (IF.fdrop (IF.fset_dist f2 (RBa.c_val h + Z.land (RIF.f_hold s2) (Z.shiftl 1 e - 1))) e)
                (RIF.if_drop e s2) (RBa.c_val h + Z.land (RIF.f_hold s2) (Z.shiftl 1 e - 1))
                (fk_drop N _ _ e (fk_set_dist N f2 s2 _ F2)) R3 eq_refl ltac:(cbn; lia)
                ltac:(lia) HLr ltac:(cbn [RIF.if_drop RIF.f_out]; lia)) as T.
  destruct (rd_tail c len (RIF.if_drop e s2) _) as [s'|s'|s' m|]; try exact I.
  destruct T as (f' & Hf' & F' & R' & Q' & O'). exists f'.
  conjs; try first [exact Hf' | exact F' | exact R' | lia].
  cbn [RIF.if_drop RIF.f_out] in O'. lia.
Qed.

Lemma ft_dist_leaf : forall k k' len f s h, frel N f s -> rng s -> IF.f_len f = len -> 0 <= len <= 258 ->
  RIF.f_out s + 258 <= N -> dent h -> tsub KDists (RBa.c_op h) = false -> RBa.c_bits h <= RIF.f_bits s ->
  match RIF.if_dodist (S k) c len s h with
  | RIF.BodyOk s' => exists f', IF.dodist (S k') x sS (RBa.code_enc h) f = IF.FCont f' /\ frel N f' s'
       /\ rng s' /\ Q s + RBa.c_bits h <= Q s' <= Q s + RBa.c_bits h + 13 /\ RIF.f_out s' = RIF.f_out s + len
  | _ => True end.
Proof.
  intros k k' len f s h F R HL HLr Hout Hd Hts Hcb.
  pose proof Hd as (Hr & Hop0 & Hbase & Hch). pose proof Hr as (Hro & Hrb & Hrv).
  rewrite fk_rd_S, fk_sd_S, (fk_code_bits h Hr).
  pose proof (fk_drop N f s (RBa.c_bits h) F) as F1.
  destruct (fk_drop_rng (RBa.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
  remember (RIF.if_drop (RBa.c_bits h) s) as s1 eqn:Es1.
  remember (IF.fdrop f (RBa.c_bits h)) as f1 eqn:Ef1.
  unfold rd_lvl, sd_lvl. rewrite (fk_code_op h Hr).
  destruct (Z.eqb_spec (Z.land (RBa.c_op h) 16) 0) as [E16|E16]; cbn [negb].
  - destruct (Z.eqb_spec (Z.land (RBa.c_op h) 64) 0) as [E64|E64].
    + exfalso. specialize (Hch E16 E64). unfold tsub in Hts. rewrite Hch in Hts. discriminate.
    + exact I.
  - destruct (Hbase E16) as (He13 & _ & _).
    assert (He0 : 0 <= Z.land (RBa.c_op h) 15) by (apply Z.land_nonneg; lia).
    pose proof (ft_dist_base len f1 s1 h F1 R1 ltac:(rewrite Ef1; exact HL) HLr
                  ltac:(rewrite Es1; exact Hout) Hd E16) as T.
    destruct (rd_base c len s1 h) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact F' | exact R' | lia].
    rewrite O', Es1. reflexivity.
Qed.

Lemma ft_dist_root : forall len f s i, frel N f s -> rng s -> IF.f_len f = len -> 0 <= len <= 258 ->
  RIF.f_out s + 258 <= N -> 15 <= RIF.f_bits s -> 0 <= i < 2 ^ IS.is_distbits sS ->
  match RIF.if_dodist RIF.tbl_fuel c len s (RIF.f_dcode c i) with
  | RIF.BodyOk s' => exists f', IF.dodist 4 x sS (RBa.code_enc (RIF.f_dcode c i)) f = IF.FCont f'
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 28 /\ RIF.f_out s' = RIF.f_out s + len
  | _ => True end.
Proof.
  intros len f s i F R HL HLr Hout H15 Hi.
  pose proof (proj1 (xr_dview _ _ _ _ X)) as Hroot.
  destruct (fk_view_at _ _ _ _ i (xr_dview _ _ _ _ X) (xr_dx _ _ _ _ X) Hi) as (Heq & Hk & Hb & Hsub).
  cbn [kent] in Hk.
  set (h := RIF.f_dcode c i) in *.
  pose proof (proj1 Hk) as Hr. pose proof Hr as (Hro & Hrb & Hrv).
  unfold RIF.tbl_fuel.
  destruct (tsub KDists (RBa.c_op h)) eqn:Ets.
  - destruct (Hsub eq_refl) as (Hb2 & Ho1 & Ho2 & Hy).
    rewrite fk_rd_S, fk_sd_S, (fk_code_bits h Hr).
    pose proof (fk_drop N f s (RBa.c_bits h) F) as F1.
    destruct (fk_drop_rng (RBa.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
    remember (RIF.if_drop (RBa.c_bits h) s) as s1 eqn:Es1.
    remember (IF.fdrop f (RBa.c_bits h)) as f1 eqn:Ef1.
    unfold rd_lvl, sd_lvl. rewrite (fk_code_op h Hr), (fk_code_val h Hr).
    unfold tsub in Ets. apply Z.eqb_eq in Ets. destruct (fk_l240 _ Ets) as (H16 & _ & H64).
    rewrite H16, H64. cbn [negb Z.eqb].
    rewrite (fr_hold _ _ _ F1), fk_zmask by lia. unfold RIF.if_low.
    pose proof (fk_low_range (RIF.f_hold s1) (RBa.c_op h) ltac:(lia)) as Hyr.
    set (y := Z.land (RIF.f_hold s1) (Z.shiftl 1 (RBa.c_op h) - 1)) in *.
    destruct (Hy y Hyr) as (Heq2 & Hk2 & Hb3 & Hts2). cbn [kent] in Hk2.
    pose proof (proj1 Hk2) as (Hro2 & Hrb2 & Hrv2).
    rewrite Heq2.
    pose proof (ft_dist_leaf 14 2 len f1 s1 (RIF.f_dcode c (RBa.c_val h + y)) F1 R1
                  ltac:(rewrite Ef1; exact HL) HLr ltac:(rewrite Es1; exact Hout) Hk2 Hts2 ltac:(lia)) as T.
    destruct (RIF.if_dodist 15 c len s1 _) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact F' | exact R' | lia].
    rewrite O', Es1. reflexivity.
  - pose proof (ft_dist_leaf 15 3 len f s h F R HL HLr Hout Hk Ets ltac:(lia)) as T.
    destruct (RIF.if_dodist 16 c len s h) as [s'|s'|s' m|]; try exact I.
    destruct T as (f' & Hf' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact F' | exact R' | lia].
Qed.

(** Length extra bits, after the (optional) byte load. *)
Lemma ft_len_ext_core : forall fa sa e v, frel N fa sa -> rng sa -> 0 <= e <= RIF.f_bits sa -> e <= 5 ->
  IF.f_len fa = v -> 0 <= v -> v + 2 ^ e <= 259 ->
  frel N (IF.fdrop (IF.fset_len fa (wrap32 (IF.f_len fa + Z.land (wrap32 (IF.f_hold fa)) (IF.zmask e)))) e)
         (RIF.if_drop e sa)
  /\ rng (RIF.if_drop e sa)
  /\ IF.f_len (IF.fdrop (IF.fset_len fa (wrap32 (IF.f_len fa + Z.land (wrap32 (IF.f_hold fa)) (IF.zmask e)))) e)
     = v + RIF.if_low e sa
  /\ 0 <= v + RIF.if_low e sa <= 258
  /\ Q (RIF.if_drop e sa) = Q sa + e /\ RIF.f_out (RIF.if_drop e sa) = RIF.f_out sa.
Proof.
  intros fa sa e v F R He He5 Hv Hv0 Hv2.
  destruct (fk_drop_rng e sa R He) as (R1 & B1 & Q1).
  pose proof (fk_low_range (RIF.f_hold sa) e ltac:(lia)) as Hlow.
  assert (Hlen : wrap32 (IF.f_len fa + Z.land (wrap32 (IF.f_hold fa)) (IF.zmask e)) = v + RIF.if_low e sa).
  { rewrite Hv, (fr_hold _ _ _ F), fk_zmask by lia. rewrite fk_low_wrap32 by lia.
    unfold RIF.if_low. apply wrap32_id. lia. }
  rewrite Hlen. unfold RIF.if_low in *.
  conjs.
  - apply fk_drop, fk_set_len, F.
  - exact R1.
  - reflexivity.
  - lia.
  - lia.
  - lia.
  - reflexivity.
Qed.

Lemma ft_len_ext : forall f s h, frel N f s -> rng s -> lent h -> Z.land (RBa.c_op h) 16 <> 0 ->
  frel N (sl_ext x (RBa.code_enc h) f) (snd (rl_ext c h s)) /\ rng (snd (rl_ext c h s))
  /\ IF.f_len (sl_ext x (RBa.code_enc h) f) = fst (rl_ext c h s) /\ 0 <= fst (rl_ext c h s) <= 258
  /\ Q (snd (rl_ext c h s)) = Q s + Z.land (RBa.c_op h) 15 /\ RIF.f_out (snd (rl_ext c h s)) = RIF.f_out s.
Proof.
  intros f s h F R Hl H16.
  destruct Hl as (Hr & Hbase & _). destruct (Hbase H16) as (He5 & Hv).
  pose proof Hr as (Hro & Hrb & Hrv). pose proof (rg_bits _ R) as Rb.
  assert (He0 : 0 <= Z.land (RBa.c_op h) 15) by (apply Z.land_nonneg; lia).
  unfold sl_ext, rl_ext. cbv zeta.
  rewrite (fk_code_val h Hr), (fk_code_op h Hr).
  set (e := Z.land (RBa.c_op h) 15) in *.
  destruct (Z.eqb_spec e 0) as [E0|E0]; cbn [negb fst snd].
  - rewrite E0 in Hv. change (2 ^ 0) with 1 in Hv.
    conjs; try first [apply fk_set_len; exact F | exact R | reflexivity | lia].
  - change (IF.f_bits (IF.fset_len f ?v)) with (IF.f_bits f). rewrite (fr_bits _ _ _ F).
    destruct (Z.ltb_spec (RIF.f_bits s) e) as [Hb|Hb]; cbv beta iota.
    + destruct (fk_pull x c sS N _ s X (fk_set_len N f s (RBa.c_val h) F) R ltac:(lia))
        as (F1 & R1 & B1 & I1 & Q1).
      destruct (ft_len_ext_core (IF.fpull x (IF.fset_len f (RBa.c_val h))) (RIF.if_load1 c s) e (RBa.c_val h)
                  F1 R1 ltac:(lia) He5 eq_refl ltac:(lia) ltac:(lia)) as (F2 & R2 & L2 & HL2 & Q2 & O2).
      conjs; try first [exact F2 | exact R2 | exact L2 | lia]. rewrite O2. reflexivity.
    + destruct (ft_len_ext_core (IF.fset_len f (RBa.c_val h)) s e (RBa.c_val h)
                  (fk_set_len N f s _ F) R ltac:(lia) He5 eq_refl ltac:(lia) ltac:(lia))
        as (F2 & R2 & L2 & HL2 & Q2 & O2).
      conjs; try first [exact F2 | exact R2 | exact L2 | lia].
Qed.

Lemma ft_len_dist : forall len f s, frel N f s -> rng s -> IF.f_len f = len -> 0 <= len <= 258 ->
  RIF.f_out s + 258 <= N ->
  match rl_dist c len s with
  | RIF.BodyOk s' => exists f', sl_dist x sS f = IF.FCont f' /\ frel N f' s' /\ rng s'
       /\ Q s <= Q s' <= Q s + 28 /\ RIF.f_out s' = RIF.f_out s + len
  | RIF.BodyEob _ => False
  | _ => True end.
Proof.
  intros len f s F R HL HLr Hout.
  unfold rl_dist, sl_dist. cbv zeta.
  destruct (ft_refill f s F R) as (F3 & R3 & B3 & Q3 & O3 & L3).
  remember (RIF.if_refill15 c s) as s3 eqn:Es3. remember (IF.fpull2_if x f) as f3 eqn:Ef3.
  rewrite (fr_hold _ _ _ F3), (xr_dmask _ _ _ _ X), (xr_fdmask _ _ _ _ X).
  pose proof (proj1 (xr_dview _ _ _ _ X)) as Hroot.
  set (i := Z.land (RIF.f_hold s3) (Z.shiftl 1 (IS.is_distbits sS) - 1)) in *.
  assert (Hi : 0 <= i < 2 ^ IS.is_distbits sS) by (apply fk_low_range; lia).
  destruct (fk_view_at _ _ _ _ i (xr_dview _ _ _ _ X) (xr_dx _ _ _ _ X) Hi) as (Heq & _ & _ & _).
  rewrite Heq.
  pose proof (ft_dist_root len f3 s3 i F3 R3 ltac:(rewrite L3; exact HL) HLr
                ltac:(rewrite O3; exact Hout) B3 Hi) as T.
  pose proof (fk_dodist_not_eob RIF.tbl_fuel c len s3 (RIF.f_dcode c i)) as NE.
  destruct (RIF.if_dodist RIF.tbl_fuel c len s3 (RIF.f_dcode c i)) as [s'|s'|s' m|]; try exact I.
  - destruct T as (f' & Hf' & F' & R' & Q' & O'). exists f'.
    conjs; try first [exact Hf' | exact F' | exact R' | lia].
  - exact (NE s' eq_refl).
Qed.

Lemma ft_len_leaf : forall k k' f s h, frel N f s -> rng s -> RIF.f_out s + 258 <= N ->
  lent h -> tsub KLens (RBa.c_op h) = false -> RBa.c_bits h <= RIF.f_bits s ->
  match RIF.if_dolen (S k) c s h with
  | RIF.BodyOk s' => exists f', IF.dolen (S k') x sS (RBa.code_enc h) f = IF.FCont f' /\ frel N f' s'
       /\ rng s' /\ Q s + RBa.c_bits h <= Q s' <= Q s + RBa.c_bits h + 33
       /\ RIF.f_out s <= RIF.f_out s' <= RIF.f_out s + 258
  | RIF.BodyEob s' => exists f', IF.dolen (S k') x sS (RBa.code_enc h) f = IF.FBreak f' IS.TYPE None
       /\ frel N f' s' /\ rng s' /\ Q s' = Q s + RBa.c_bits h /\ RIF.f_out s' = RIF.f_out s
  | _ => True end.
Proof.
  intros k k' f s h F R Hout Hl Hts Hcb.
  pose proof Hl as (Hr & Hbase & Hch). pose proof Hr as (Hro & Hrb & Hrv).
  rewrite fk_rl_S, fk_sl_S, (fk_code_bits h Hr).
  pose proof (fk_drop N f s (RBa.c_bits h) F) as F1.
  destruct (fk_drop_rng (RBa.c_bits h) s R ltac:(lia)) as (R1 & B1 & Q1).
  assert (O1 : RIF.f_out (RIF.if_drop (RBa.c_bits h) s) = RIF.f_out s) by reflexivity.
  remember (RIF.if_drop (RBa.c_bits h) s) as s1 eqn:Es1.
  remember (IF.fdrop f (RBa.c_bits h)) as f1 eqn:Ef1.
  pose proof (rg_out _ R1) as Ro1.
  unfold rl_lvl, sl_lvl. rewrite (fk_code_op h Hr).
  destruct (Z.eqb_spec (RBa.c_op h) 0) as [E0|E0]; cbv beta iota.
  - unfold sl_lit. cbv zeta. rewrite (fk_code_val h Hr).
    eexists. split; [reflexivity|].
    change (IF.f_out (IF.fset_ob ?g ?v)) with (IF.f_out g). rewrite fk_wrap8_u8.
    destruct R1 as [Rb1 Rh1 Ri1 _].
    conjs.
    + apply fk_put; [exact F1|lia].
    + constructor; cbn [RIF.if_put RIF.f_in RIF.f_out RIF.f_hold RIF.f_bits]; first [exact Rb1 | exact Rh1 | exact Ri1 | lia].
    + unfold Q in *. cbn [RIF.if_put RIF.f_in RIF.f_bits]. lia.
    + unfold Q in *. cbn [RIF.if_put RIF.f_in RIF.f_bits]. lia.
    + cbn [RIF.if_put RIF.f_out]. lia.
    + cbn [RIF.if_put RIF.f_out]. lia.
  - destruct (Z.eqb_spec (Z.land (RBa.c_op h) 16) 0) as [E16|E16]; cbn [negb].
    + destruct (Z.eqb_spec (Z.land (RBa.c_op h) 64) 0) as [E64|E64].
      * exfalso. specialize (Hch E0 E16 E64). unfold tsub in Hts.
        rewrite (proj2 (Z.eqb_neq _ _) E0), Hch in Hts. discriminate.
      * destruct (Z.eqb_spec (Z.land (RBa.c_op h) 32) 0) as [E32|E32]; cbn [negb].
        -- exact I.
        -- eexists. split; [reflexivity|].
           conjs; try first [exact F1 | exact R1 | lia].
    + destruct (ft_len_ext f1 s1 h F1 R1 Hl E16) as (F2 & R2 & L2 & HL2 & Q2 & O2).
      destruct (rl_ext c h s1) as [L s2] eqn:Ee. cbn [fst snd] in F2, R2, L2, HL2, Q2, O2.
      cbv beta iota.
      remember (sl_ext x (RBa.code_enc h) f1) as f2 eqn:Ef2.
      destruct (Hbase E16) as (He5 & _).
      assert (He0 : 0 <= Z.land (RBa.c_op h) 15) by (apply Z.land_nonneg; lia).
      pose proof (ft_len_dist L f2 s2 F2 R2 L2 HL2 ltac:(lia)) as T.
      destruct (rl_dist c L s2) as [s'|s'|s' m|]; try exact I; [|destruct T].
      destruct T as (f' & Hf' & F' & R' & Q' & O'). exists f'.
      conjs; try first [exact Hf' | exact F' | exact R' | lia].
Qed.

Lemma ft_len_root : forall f s i, frel N f s -> rng s -> RIF.f_out s + 258 <= N -> 15 <= RIF.f_bits s ->
  0 <= i < 2 ^ IS.is_lenbits sS ->
  match RIF.if_dolen RIF.tbl_fuel c s (RIF.f_lcode c i) with
  | RIF.BodyOk s' => exists f', IF.dolen 4 x sS (RBa.code_enc (RIF.f_lcode c i)) f = IF.FCont f'
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 48 /\ RIF.f_out s <= RIF.f_out s' <= RIF.f_out s + 258
  | RIF.BodyEob s' => exists f', IF.dolen 4 x sS (RBa.code_enc (RIF.f_lcode c i)) f = IF.FBreak f' IS.TYPE None
       /\ frel N f' s' /\ rng s' /\ Q s <= Q s' <= Q s + 48 /\ RIF.f_out s' = RIF.f_out s
  | _ => True end.
Proof.
  ltac2:(KReplay.run1z (kr_t_IFastTrip ()) [] "#/NEp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g001OS11g0030S12g003NS13p,1Nf2f1O3g004kS14f2O1g006GS15g006cS16g007@S17f3!sB$8`S18g009>S19g009cS1:Q19!s%2g00:HS1;O1O1O1S1<O1S1=O1S1>O1S1?O1S1@!sA%AO2p,1NO2Q15Q18Q1:!s%'!sd$S1BO1S1CO1S1Dg00:mS1Ef4O1O2g00<NS1FQ!t|$<iS1Gf4O2S1Hg00=GS1If4g00=cS1J!t$$9!sz+Kg00>@S1Lp,2sSO1O2S1MO2!sz$?_S1NQ!s}$!s\$;O1Q!sO-!s=$!s5'Q1DO2S1OO2S1PQ12!s]'Gf0O2S1QQ1If0Q!t%%Q1Fg00@:S1RQ!wL$@TS1S!so$g00B0S1T!s|&f1O3S1Ug00COS1Vg00DnS1Wp,1cf!ty$XO1O3!sv%FPS1YQ1XO1Q!v$'GkS1ZQ1U!u-3Fg00IIS1[g00J`S1\Q1UO2Q1Rg00L:S1]g00LZS1^Q1\g00N1S1_!sm$!v5$OMS1`!tD$Q!u7$Q1ZQ!u5&Q!u0,2O3S1a!tH03!vj3_Q1aO1S1bO!vN+6!vq/!s>$DO2!vn'!vd'JQ1K!sd$!tD43O3O1O2!w+%6g00OmS1c!sO64O3!v}$!t&+!u@%!sN40O3S1dQ1VQ!w=&!x=$e!uD+YQ1e!w8'!v#$d!|+$QJS1fQ1D!w>/S1gO!t:+]Q!v|$!u<$d!vw&QgS1hO3Q1[!s@$d!u>%O2O2i201zpB2120pB1000i211ypB112!ud&!s=%!sV'!sK'21x!sK$2g00RGp,1xp,1c!t`$p,1Np,1XO5S1iO3Q1Pg00Sf!uy5O2!uq&!x:/Q1\f6Q1ig00U!s~;f1O8!vy?6O3!vv-6O2S1j!{5,VcS1k!u~$j!y4'g00X>S1lQ1j!{83!vp,g00Y[S1m!sK$O2Q!zi2l!t>'7O2S1nO1S1o!za?mQ!sK%p!za:p!za@m!t<'8O2S1qO1S1r!z\'!v7<!zw%[6S1s!se'9O2S1t!zo%S1u!vW/Q1uO2S1v!u3+!vS%v!t~,lQ1vO1Q!z<%!z9/m!s?$O2Q1hO3!yO/!yo;!x<?7!tc&n!tW2n!tW,o!wz;!ve&!wp4q!#3E@r!wZ:r!wZCt!#3&+!wL?Q!wG,:O2S1w!wG'x!wG1xO2S1y!un2y!wG0y!wG;y!wGNg00\RS1zp-0g00^5S1{g00_XS1|!y<%Q1qO4g00a;S1}Q10!s%$F!#7~$aUS1~g00c6S20g00dUS21Q!s%'g00e4S22O1O1S23O1S24O1S25!~:%!v8$VQ!ux$<O5S26g00eSS27f0!un+!#?-$0f1O3S2!~X%4f1!#5s%!}v&g4S29f;O1Q29f1!#<4&!s2%Q16Q!sC&!#=:%!s%+!#>B&!tm%:!s,%;!v>%S2<!w/'7!sc%7!t$,!s2%!x:$!sC&AO2!s$/i232f'pB0123O2Q!vU1Q1~Q!ua$hLS2=f0g00imS2>g00kFS2?Q12O!ud$@!uy%!ul32<!yt'!tU&!tR$!xY'O2!tE'g00khS2AQ2Ai242s'i252s0i261mn0112200041112!s'%2012512600f0!}G<9!zc&t!zW2w!zW0wO!#6H;!z^$w!#6C?;O2S2BO1S2C!#6C@!sK%D!}g9!s>%!#6CD<O2S2EO1S2FO!}uQ=O2S2G!}u&2H!}u02HO2S2I!vD12I!vD/2I!}u:!s]$!}uK!t+-B!t++!vW0!t-1!v5%!w@32EO!#5k>2F!w&:F!w&B2G!#5kS>O2S2J!vt'K!vt1KO2S2L!vt2L!vt0L!vt;L!vtLQ1zp-0Q1{Q!#5Z%=Q2EO4!}~70Q!#4|1!u1$@O5S2MQ!#4w-!#4j7Q29f?!#4e>!sC$!#4A'!#JU'7!s?$!#4A;?!#4A5!#4;>MQ!#3r;N!#3r3?!#3r6Q2AQ2A!#3\D!ww%G!ww0J!#33@2J!#33??O2S2OO1S2P!#33A!sK$Q!{/:QO!#33G@O2S2RO1S2SO!{=QAO2S2T!{='U!{=1UO2S2V!{=2V!vD0V!{=;V!{=N!z2%P!~{=Q!w072R!~{AS!vr:S!vrB2T!~{TBO2S2W!vd'X!vd1XO2S2Y!vd2Y!vd0Y!vd;Y!vdJ!~y4AQ2R!~yKWO1fDO5S2Z!~yIC!~y?C!~y0[!u['7!s?$!~y<C!~yRZ!~y=[!~y4C!~y_!wg%T!~kBW!~k@CO2S2\!zl@1mQ2\O1S2]!zt:]O!~hHDO2!z|TEO2!zy'^!zy1^O2S2_!zy2_!zy0_!zy;_!zyK2\g00lDQ1NQ1Yf0!x5$g00m_S2`!u7%g00n8S2aQ1m!sF%8Q1=O1S2bO2Q1GO3!z_&5Q!sJ%!xf$DO2S2c!#_B&!#^C'2dO1S2e!zB&6Q1s!sU%!vf$2c!vW%!sZ%!#`9$2f!tz/!t`&!tX+!tK&!s:$!tK,!tg+!s@02!u1&?O1S2g!sH73O!#J,4C!#J&&O1S2h!s\&!vk+!s++O2!#Vb$!v`$f0Q1Y!}n11G!tQ&O2Q1I!t]/!t5%?!t/%iO1S2j!yU+!sa+l!sa-!s2$Q!sL-!sI%s!sI-s!t+2!s%42i!uM,!uU,k!zx'!#4|1Hf3!#4{Hf5O1fKO5S2l!#4zHJ!#4z>J!#4z/m!ub'7!s?$!#4z;!sC$!#4zMl!#4z<m!#4z3J!#4z^!xw-4!xw-4!x<1!xb-5!xb-5!xb9!sI,!s2$Q!x2,!sq16!sq-6!sq9!sI,!s2$!sq&!x{4Lf7!x{J9O1fOO5S2n!x{IN!x{?N!x{0o!u0'7!s?$!x{<N!x{Rn!x{=o!x{4N!x{hlf8!wb-8!wb99!wb-9!wb-!#8=%f:!sF%]g00nVS2pQ1]f0O!#8d2f;O1O2f0O3!s<$!sB1=!sB,RQ1]f1!#<>3!#J`$!#<2+S2q!ts'!#<5'f?!tX%!s=%!#^i/!sB+!#<5<f@O!#<+JfA!#;{&r!#;{0rO2S2s!#;{1sO!#;{-sO!#;{9s!to%!#;{;S2t!#Cy4!#]q,!s%=5O1S2uO1S2v!#6v4wO1S2xO1S2y!|q$Tf?O4S2z!|tHAO1fWO5S2{!|tIV!|t?V!|t0|!vR'7!s?$!|t<V!|tR{!|t=|!|t4V!|t[i274Hsub!x,$7i283Ets!s3$8f1!{d3<O!yb$}!{[&!sC%`!{i5>O!#Du@f>!{f>>!{fD?!{fM@!{f'~!{f1~O2S30!{f130!{f/30!{f:!s]$!#Dc@S31!s;%f0Q2p!vD%O2S32O1Q3!x1%qQ2t!|+-!{9%Uf@!#9+IBO1fXO5S33!{6IW!{6?W!{6/34!uz'7!s?$!{6<W!{6Q33!{6<34!{64W!#9+^!zE'A!zECB!zE>B!zEDC!zEMD!zE&35!zE035O2S36!zE26!zE06!zE;6!zEB!ue5C!ue>C!ueDD!ueME!ue'7!ue17O2S38!ue28!ue08!ue;8!ue@!|Y4YfD!|YJFO1f\O5S39!|Y+S3:Q!|\?[!|\?[!|\0;!uR'7!s?$!|\<[!|\&S3<O!|_J9!|_$S3=!tz73;!|b4[O!#Va`!y_,E!y_>F!y_D!#iNLfH!y_'>!y_1>O2S3?!y_2?!y_0?!y_;?!y_B!uL8G!uLDH!uLMI!uL'@!uL1@O2S3A!uL2A!uL0A!uL;A!uL>!|'4]fH!|'JJO1f`O5S3B!#9^H_!|$?_!|$0C!uM'7!s?$!|$<_!|$+D!s_%EO!|'FB!#9d<C!|$4_!~S%FO!|']!yF2I!yFDK!yFML!yF'G!yF1GO2S3H!yF2H!yF0H!yF;H!yF>g00o0S3IQ1zg00oNS3JQ2xp,1cg010kS3KQ1lfK!y1$2S3LfKO4Q1z!y}%f0!yoHNO1fdO5S3!#rIIc!yo?c!yo0!#rI,c!yo?c!yo+O!xg'O2S3P!yoA!#rO<3!#rO4c!#6q+S3Q!#HhR91i!sW$9Q3IQ1~g012MS3RQ24!vi0KO1g013jS3SfaQ1Z!s:&O1S3TO2O5Q1~!~`&!x6+Q!x1%LO1faO2S3UfLO4S3V!ug5f2!wf,!v9Af2!v8%!u^U:1f!sW$:!u^$2!ys&!s0$!u,%!tf6Q!u~5NO1Q3Sfdf2O2O5S3W!u0KQ3W!u1Y!sR$0g015Ip,1Nfaf`!|$'^O5!$0O%Q!w]%!s=$O2Q3LO3g016g!wG+f^g018IS3X!~y$!#l0+S3YQ1IQ1GQ1KO2S3Z!{%$G!#lS0!sF%M!}x-000S3[!sR'!s`$\Q2Ag0191S3]!t30f1O3pB0000i2;2Ha!uH$;S3^Q!sZ$!sk'!t,/!sF$_!|r'GQ1sfN!tY+!s2$Q2k!#43+GQ1lfO!}7+!s2$Q1Efd!#5V$fD!sm,P!sm-Q!sm7R!sG+!s2$Q2j!sG2S!t6-S!t6%h!t6&I!sL,T!sm-U!sm5mfV!sG+!s2$!t65W!t6-W!t6%l!t6&Q!sm,X!sm-Y!sm3fn!sB$fn!v|$!t+0[!t+-[!t+%p!t+&i!sc&pO2S3`Q1Ifq!sf$fPQ32!#61%!#Lm&^O!#LmA^!t6%!#A#7!sB&!#:_=_O!#:_K`!#:_&a!#:_0aO2S3b!#:_1!$JZ,lQ3bO!#:_9b!to%!#qq>-0!tc$!s%&g019US3cg01:5S3dg01:aS3eg01;MS3f!sI%<6S3gQ12Q2vO2Q!s<$Q!s7&uO2S3h!s:15O2S3i!s:11Q2!#m{$!s6&2O2S3jO3S3kO3O3!~]$<_S3lO2g01=KS3mQ3dO1!s?$=kS3n!s5$g01>KS3o!t$$o!tl%>iS3pQ12O1f!s;,?GS3qQ12f4O2S3rf4Q!sJ&O4S3sO4f1!sQ%!s='f4Q!sV%3O2S3tO4O4g01?eS3u!sF$g01@CS3vg01@gS3w!s;'ARS3xg01B1S3yQ3yg01BQS3zg01C1S3{Q!sQ&Q3xQ!sG$Q!sB%US3|!tx%D@S3}!s1&cS3~!w_$BO2S40Q!s4&9Q2!~x$S4!v-%EFS42g01EmS43!sH$DO2S4!u&%FPS45O7Q2?Q3yO1Q3v!tR7Q!ti9Q!td$Q!s|&!{|%O2S46Q42Q41O4Q!t&d!uJ&;O2S47g01G0S48Q40!t&g!u-&GO2S49!u%$7!s}&S4:!t$Bg01GWS4;!tDV!v<%!u8'S4<g01H;S4=!s[7f6O6S4>O7S4?!uca4Q4!vm+9!wq+@!tU+A!t,+!uL:4:!t0B7!uO$!sx,BO7O8!s$,g01H_!sf,zO2S4Cg01IAf0f2Q3!#4O%g01J3f0f2O!$&H$dg01J_!wp%f1O3O4S4Di2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?i2@4__x!#@6$@i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__p!s^%C!#5d1!#8B$f!~c$!#85%!#8j'f4O2S4E!#7{$f2f4O3!#9m%3O2S4F!#9@0f6O2S4Gf8O2S4H!s?$D!s:%I!#;3+!s6$JQ15f6f7!#7U/!s+A12?!s+$@!s+$A!s+$B!s+$Cf0Q1OQ1mf`!#;--Q1EfuO1Q1lf`O1fFfJfNf;fnfpO;i2D7__arith!vx$D!s+$7i2E2H6!vD$Ei2F2H5!s2$Ff1f0O2n20010!s#$12!s/&i2G2H!w+%Gi2H2H!wF%H!sX?I2H!wz%Ii2J2H!w\%J!sX?K2H!#E8$Ki2L1H!s1$L!sW?M7__sat16!uN$Mi2N!s7&7!s7$NO!#fY$4Q3U!#>i/E!s7&fQ1Efa!v[%LO1O2O!$+$'9!sI&6Q29!sI2!#>A'4!#Jt%MO1fbO2S4K!t42!s7%!t4$b!si%M!t43!sI%!t4$!sI1O2!#L29NO1fcO2fN!#Wx7!#JD4PO1Q3SffQ1l!#EG$O5S4L!#Q;He!#Q;>e!#Q;-4M!{b'7!s?$!#Q;;!sC$AO2S4NO!#Q;'!#Ks?4L!#Q8;4M!#Q83e!#a'^!x@'OO1fdO2!x=2!sB%PO1feO2S4O!xK+!uJ$!v|'!xK/O!vK0!sI,!#Dr/!t#'QO1ffO2S4P!t#+f!s\%Q!t#4P!t#+!sI3!yJ8RO1fgO2fR!yJJT!yJ%jQ!#J[&O5S4Q!yJIi!yJ?i!yJ0R!yJ,i!yJ?i!yJ+S!yJKQ!yJ=R!yJ4iO!#q3c!x3'SO1fh!yP%f!#NL%!s=&!#3d1K!vz&fi!sT%!v=+!w9+3Q2p!tv&!$g/%!u,&!sc&UO1fj!sc%!sH%3!s?&VO1fkO2Q11!sh$1!$'z'1f0!sI&WO1fl!t2$3SfnQ1l!#Nz&!#wf$0!sY+0f0Q3SfoQ1lfY!te&!#W[%mfZO!#W[,1]Q1zg01K>S4TQ1m!#O0$GO2S4Ug01K[S4Vg01M>S4Wg01N_S4XQ1sf[O1!#<p$O1!sj+P8S4YQ4T!$<0%[O!$<l+!#Hi$PVS4Z!tJ$1!sX%Q6S4[p,1cf[f4O3g01RS!s5$!$og$4\i2O3leni2P2s!#9E$!xF%12012O12P!tK%!tC2!$=g%2Q1{!|`&f4!#O4&!#OQ$[!t^$T1S4]!s\&!uB$2O2O4!sy'!uA218Q1>O1S4^!uI/URS4_f4!s2$W5S4`f4g01XXS4aO2n!#;D&20000!s4>1!s41S4b!|+61]!|2$Tf!#Gv&cg01ZCS4dQ1Vf]!#AG&e!sO'!u6&f2!wL2[`S4f!#3?'g01]>S4gp,1x!sn,3O3S4h!tA+!sm&!vv+20!#4&0!#SW7c!su&O1Q2ag01^[S4i!vI&`;S4jf!$GF&3f4O5!u,5!w0-Q2=f4Q2>Q!$d'+4k!s;$g01aZS4lg01c!#SF%cTO2S4mO3S4n!wI]o!#67Hr!#67>r!#67/p!#67+rO!#67=!sC$AO2S4q!#65+S4r!#6:@o!#6:<p!#6:3r!#fp,4s!#b,V!#3V&s!#3V0!zx@Q1mf]!#3f'tQ!zj4!sG'!zo-Q!zE1!sH+!zJOf2Q2aQ!z;%Q4j!sj&!z;>!t4'!z@/4kQ!ye_u!ye,!x8Cu!x8%!w^Yg01eP!u?&!#8;&!u7$S4v!uS,ZO1Q!$L0&2S4wfM!#]s%RQ1]Q4v!$5Q-4w!s4$O2!sG-YQ4UO1!sL0!#7$/!t%'!sH&!#9a+!te&\!te&Q4VQ4WQ!#9J$\O1O1f5!#9J+!wV0\!y-3!#9@+Q!#9;%\f5O3Q4\!#8wF\!#8w95!#8w0\O1Q!#8r$\!tj&!#8r:\!yF3_f5O1Q4`f5Q!#8[^!|^B^!vh+dQ1Vf^!tt%!{66^!v^3!#8R+Q!#8M+!sf%3O3!}'3^!}'SQ1s!s[%!}0$5!}0+^!}0-5!}08^!vh22=f5!#8J/!s8%4lQ4mO3!}I]x!#80Hs!#80>s!#80%S4y!#6K$z!#83+s!#83>s!#83'{!#83+!~vAx!#80<z!#803s!#GDa!~C%t!~C:^!~C6!#kI'!sQ&!#UZ$!se,2!%=B$!#rY%4!$Cd%!#Cq$!s[,2!%53$`O3S4}!sR%Q4}!sR&3f2!sg'g01f3!t1%f1!#Vg/!s-%!#5e$6i2Q1n!s1$Q!tp&4|pB1126!s+$Qf0!uH&`!uH&S4~!#^C%!vq&!s6$O3g01fSQ1mfaO!uN&!#Oq&!sf%aO!$\Z/!sC5!{8'3!s]5!$\o&O2!s~5b!s~?b!s~<b!s~1!#7%5c!#7%6cO1O1f<!#7%9c!#7%Dcf<!#7%Kc!#7%9<!#7%0c!#7%'c!tj&!#7%:c!#7%4<!#7%$<!#7%~e!#7%0e!tt%!#5/5e!#7%G!sf%!#7%5e!vN&S50!#7+Oe!#7+'<!#7+'e!#7+,<!#7+7e!vk&S51!#7/,<!#7/3<!#7/c52!#7/Hz!#7/>zO!#H9,5!#y='7!s?$!#7+;zO!$ITO52!#7%;5!}6'!#7%+z!#WGc!wP%d!~a9!w^%!tE'!y&%3!#3G4f!#3&;f!#3&-!#3$5g!#3$6gO1O1f@!#3$9g!#3$Dgf@!#3$Kg!#3$9@!#3$0g!#3$'g!tj&!#3$:g!#3$4@!#3$$@!#3$~i!#3$0i!tt%!}'6i!#3$G!sf%!#3$5i!#3$'4!#3$Oi!#3$'@!#3$'i!#3$,@!#3$7iO!#C-3@!~}4@!~}e5!~}I~!~}?~!~}06!~},~!~}?~!~}R5!~}=6!~}4~!~}jh!~?6!xn%!#a''GQ1!#>A6k!zU&S57!~B0k!~B$DO2O1S58!|U/f!#9p$S59!~;9kfD!~;<S5:!~>3k!~>:D!~>1k!~>+k!tf&!~>$S5;!~A6k!~A5D!~A%D!~A6S5<!~Dlm!vm+=!~G&m!t}%S5>!|M-c!~6<!sU%3O3S5?!~93mO!#N>Um!~6+D!~6+m!~6-DO5S5@!~96m!vc1S5AQ2=fD!~<4D!~<9S5B!~?OC!~?Hp+01!%-n>!sF+!~E+D!~E+!sB'!~H;!sF+!~K0S5E!~NAC!~N=D!~N3!t1&!#_]'5F!#_]^!~0457Q!}a1!sJ$!zL$GO1S5HQ!}5+59Q5;Q!{_h5=Q!{B+5HQ!zu,cQ5@Q!xtQI!xt,!w>CI!w>%!vaZ!}d%j!}d&!u$$!$uX&4!%-t%!#]L1f1!#5v/!|Q$fF!#A:,5H!#5d6mfF!#@yB5G!#5M,F!#5M0m!#5M'm!t=&!#5M%J!sc'AQ4_fF!#54$F!#@Owf3!#4y%o!tQ%!xZ,!#4q8!sM%!#@%+5G!#4ZJo!#4Z'F!#4Z'oO1O1S5K!#4]%F!#?m7o!#?m4F!#4W3F!#?mdL!#4TKE!#4TAE!#4T/M!#4T/E!#4TAE!#4T5N!|<A!$&h<5M!#4T6E!#4T-O!|qQi2R4Ets1pB112R!#\:-1`!|g&g01h1!s;0]Q1]p-0f0g01hMS5PQ2Ai2S1b!t:$S!we'i2T1e!t[$Tg01hjS5QQ1`f0O6Q5Pg01iF!#^t6!z|$nO1fEO!#Pv0!%[?&!~6,n!~6$GO2S5R!sJ&4Q5R!xO5D!xO$!sA$S5S!wo%5S!xO,D!xO&S5TO!$nb,7!sB'17!sb&U!sb&U!xO,D!xO&S5V!xT/!wK'f0O2pB212L!s8$R!w#-h!#4h&3I!#u_$ieS5Wf!yH$!#8{&5J!vB6!}XPf2Q!}G/S5X!#7^,!zHBX!#7^%O!#;A^fg01kFS5Y!$OK-l!|>%!$F^'5Z!ujoQ5WfHO1f2!un/[!unM[!un_g01kfQ!x7'!ua$Q3YQ3[Q3^Q!$WI1n!us%\!$V]%nO!$V]$S5]!sJ'!#6S$2S5^fd!s^,p!s:%_!s^&q!s^+`!t,-lfr!sM%a!$VT%rO!$UD$S5b!t,,s!sJ%c!$Ts&Q1lft!s:%d!s^&u!s^+e!t,-mfv!sM%f!$VK%v!sM+g!sJ,w!sJ%hfq!s:,x!s:%i!s^&y!s^+j!t,+p+01OO2S5kQ1I!s3$Q1MO2S5l!sm,{!sm%mp+01J!s],QO2S5n!s]&R!s]&ofpQ32O1S5p!xV'2Q1l!#P@$!$W4>~!zg%!s=%!$W41!sB&!$W4<p+01!%5,Lp+01!%50&5qO!$W:-5qO2S5r!tq+kQ1\Q5!%nW,lQ5rO!$W:8!s]$!%+HA5sp-0!$HZ%!$UN%Q!$UG%!$TD%1O2Q!$T8%!$MB:!$LR:!$NC83O6Q!$OR]!$Pe'5t!t0;4O6S5uO7!$R1,4:O8Q4CQ4!$H3$<!$LH$!$L?$!}t$?!s+$Ci2U4__p!~\%U!v:,1Ff1!y:1f0O2!#3n$!z@%f1!w#0!$JF$C!s+$Uf0!y_9!xg&!ybEB!ybPC!yb'v!yb1vO2S5w!yb2!%ku/5w!yb;w!yb@S5x!|i+!uK&!|l/S5y!ud,f1O4!$L^-!w1$E!s+$!$LR=!sF$G!s+$H!sLBI!s+$J!sLBK!s+$!$L/?V!$Kv$65!tw$Vi2W!s7&!$L@$W!#3=+G!#9r%EO1Q5ZO2S5zO2Q1IQ5z!$c$+l!x3+!sS%FO1Q1fQ!#;f0mO!#;f/!y+$fSf0f1!xkFfn!zV%S5{!xh1{O2S5|!xh2|!xh0|!xh;|!xh2!tTEo!z>'}!tT1}O2S5~!tT2~!tT0~!tT;~!tT0!%#%,!#NP$I!#NP0p!#>B'4!#?9\r!$<X%60O3fIO5S61!#JxKH!#JxAH!#Jx-6!#EO0HO!#Jx@!sF$!#csL61!#Ju;6!$F4+!#Ju,HO!$H>c!vp:qO1f3O2S63!y/063O2!y+1!s?'0O2S64!y8/64!y8:64!y82!sr2!tP%s!$2;&S65!s}05!s};5!s}-!z54M!t+1t!$\m$!z5avO1f8O2S66O3fMO5S67!z5LL!z5BL!z508!z50L!z5BL!z5R7!z5=8!z57L!z5_!xX5uO1!$`i$!xU/!yn'6O2S69!xa;9!xa0!sb2!t+%wO1f9!vd%:!sm;:!sm+!yN4Q!st1xO1f:!yNcz!$$]$S6;O3fQO5S6<!yNLP!yNBP!yN0=!yN0P!yNBP!yNR<!yN==!yN7PO!%>F`!xH2yO1f!u`%!xE9!yY';O2!xN-NQ1Y!sn1{O1f=!vN%>O1S6?!uH$!%iB&2a!y9$!s@$@Q!%js9!sw1|O1f>!sw%AO1S6B!$t&$6CQ!%jy/Q!sD%D!#?^%6CO2O2Q!%jp86@!tD+!td'6B!%jh8!tZ1}O1f?!tZ%EO!$$'/!sX;~!#~/'1S6FQ!%jt@5O3Q!vO%!z#&GQ6BO2Q1I!tn$!%df6!um&G!sL&G!%_736D!sA&DQ!%ij4!}M&VQ6E!}9^p!#O\$fAO2S6HO3fVO5S6I!}<LU!}<BU!}<0JQ!}</U!}<BU!}<RI!}<=J!}<7U!}<_!wj+F!wj&F!xS:!}3'HO2S6KO1S6L!sX&L!%dp5Q!sI%M!sI&M!%jG:!zh0p!#Kl%B!w+%NO1S6O!sh&O!t38!sI$P!sI&P!%ja3!yr&Z!t44BO1f!}T$!z1bD!#db$S6QO3fZO5S6R!z1LY!z1BY!z10SQ!z1/Y!z1BY!z1RR!z1=S!z17Y!z1g!xl6C!$$J'1S6T!xF&T!xi7!zM'Q!sR%U!sR&U!xr'!#d7%V!t14E!#q[$S6VO2S6WO!$f#-!yH+^!s]4F!#il$O2O4S6X!yKDf2f^O5S6Y!x}L]!x}B]!x}0Z!x}0]!x}B]!x}RY!x}=Z!x}7]!x}[!sR$0g01mIS6[Q2wQ23f[f]Q6Wfhfd!x4'!t3$!$^B&5Q16f0!uF$!&aJ$!sk%p+01VQ17f]O1f^O6f>f9!$m>%!#UJ$!u{$!#UJ1!y#&O!#UM/S6\O!#N\%fFQ6\O3S6]eQ6]!#gy/!%BB%!si$!%Lq$!%B4+!s;$!%Nw%!%B4$!#\?,J!t4%!#<f-!%AY%!%B0%!sL$K!%B0-!uX$;!%B#0J!sR0!sx012;!|:7!{2+JO1fK!u`%^O1S6_!|K&_!%A^%5!}Q7KO1fL!s[%`O1S6aQ1EfcO1O2f5!t9=LO1fM!s\%b!v-+!sM5MO1fN!sM%cO!%C54!sV4NO1fO!sV%dO1S6e!u8&e!%AP%!u88OO1fP!zb$1Q1Efg!u2$:!t3=PO1fQ!t3%f!u2+!sM5QO1fR!s}%S6g!%D13!sV4RO1fS!s}%hO1S6i!u2&i!u2?SO1fT!u2,k!u2$B!t3=TO1fU!t3%j!u2+!sM5UO1fV!sM%kO!%E,2W!s]$fW!z&0V!z&%!tu:WO1fX!tu,o!tu$X!sv&Y!sv%Z!sv0Y!sv'!zn,p!~K%!yC'!s5&!zZ?[O1f\!tE,sO1O2!x0$!sz0\!sz1]!z#6p+01^!xZ,!s5&!w_?_!%Wb$O2S6l!tL%w!tL'U!s}0`!s}1aO!%JL4p+01!|4$S6m!ww%!s8&!tO?c!%&p%2S6n!tO%{!tO']!t$0d!xv,p+01e!tO3p+02:!sH$!s0$!%Jk%!tB8g!$}b%!{Y$oQ1Ep!#q'&p+025!sv,<!sv+=!%Oa$+01\!%J~3p+0!&f51!#f\'!#7P/!{0&!s@%!#l=4!sE&!#l=@!|H$!z0+!#^q>p+01l!#d}%6pO!#^t/pO2S6q!#^w06q!tk,lQ6qO!#WB9q!tu%!#ry=Q3ZfSf0f7O2i2X1!%SQ$XS6rQ3Z!#9G5!#iS%!sh$Xp!%=322Q3cQ3dQ3e!%Jz&!%K?%g01o1S6s!s1&Z!s-$20;!#~]&6tQ3iO3!%KX04O2S6uQ3kO3S6vO3O3Q3lO!#to'O3!#tq+!%K5+!s+'rf5!%Jo+f2!s2-!sU+tf5!s1'qQ12f5O2S6w!s^/O4O4!#ulB!%B~Dg020YS6x!s7$4!%D>&<O2S6yO3S6z!%H#g@Q48Q!t3%!t0%2dO2S6{!t>':!%Ki&6|O3!t@g6|!t@$y!#wO&6}!suC!#x]\!t4-~!#x]:7O6S70O7S71!%I+e6{!vB34B!%G~+!#yZE@!s+$A!s+$Bi2Y4__x!%C%$Y!s+$!%FY42Q15f0Q1fQ1Df3O2S72!~1&2f2Q1ff3f5!%4-+f6f5O3S73Q4HQ4IQ15f5f6O2S74!#Yc4!s+2!%Ev<Y!#zn$f!%E|$lp+01mO!%F#0p+02B!s0'1FO1!#7\6mO1fnO2O2S75O1fbp+0!$'7$[p+02;p+02=O;!#xn,W!%FT&Z3H1!%E{$Zi2[3H1!%E|$[!#wh>\3H1!#Hi$\i2]3H1!%E~$]!sZ?^3H1!#Fk$^i2_2H9!s2$_!sY?`2H8!sL$`i2a2H!#zq$a!#ywA!#{9~!#{9Y!#{-$!w=%i2b!#{4%!%H=$bi2c!s7&8!s7$ci2d5heq_y!s5$dO;!#Qx3]Q6W!#X'G!#S$4GO1fH!y>%6O1f]O5S7!#onF!$[L$_!z;%76O1O2S78!#R3978Q1!&PF$=O1O1S79!#;B&!%w;F7!#oH<!#=j$!t7&78O3Q!%w4XQ6XQ1zQ!%t;C!vj16^!%{,%7:!vPL!%Ke$!sa$O2S7;!vP;;Q!vC+!se&7!sb%!#UP9!sC%AO2S7!&+87S7=!vy7:!vyJ;O!$kU4b!#U_6S7>!w7H!w-%1!w-I`O1faO5S7?!w-+S7@Q!#Y[A`!#Y[A`!#Y[-7A!w-+!sB'!#Y[>`O!#Y[O7?!w-$S7B!u'77A!#Y^6`!#Y^Zi2e1TpB112ef0Q11Q!xi2!vX%!&}='2O3S7!&&4$4f2!zp5cO1Q6aO2S7DQ29!&Wo&5!s2&!zk$D!zk6!%|2%2!v`-2O1Q!%{{-!uM'!xsIbO1fbO5S7E!$K<7f3O3S7!u1%4f3!x}5a!x}%3!u6-3!x}/a!x}0G!x}0a!uC%3!uC-3!x}/a!x}>f!uPDcO1fcO5S7H!uP94O3S7!%^T$4f4!wh5!%Rt$!sn$O2S7JQ29!&Wk&5!s2&!wm$J!wm6!%Vd%4!uP-4O1Q!%VU0!u4@d!&&q%7KQ2!|@%!u4/1!#A[$L!u4&5!u45fO1Q6eO2S7MQ29!&Y'&5!s2&!u/$M!u/6f!u/%5!u/-!sU&!sC'AO2S7!u>-!y}IfO1ffO5S7O!wS97O3S7P!uE&7!y}5!%[3%7!u=-7!y}/!%[6/7Q!uG+!sB'17!sb,!s2%!y},e!y}B!#3r$!u/$3!u/24f8O3S7!%V&$4f8!wN5iO1Q6gO2S7SQ29!&XG&5!s2&!wN$S!wN6!%Vq%8!u&-8O1Q!%Vb-!tU-5f9O3S7T!tU&9!tU5jO!{3%h!{3%UQ29!&YX&5!s2&!tZ$U!tZ6!sb$7!sU,!s2%!y&&j!y&+!$U^'!y$IjO1fjO5S7W!y$9;O3S7X!uH&;!y$5!%Zi%;!u;-;!y$/!%Zl/7Y!y$0!v|&;!uH-;!y$/i!y$B!tr%7!tr%!#m^$4f<!w<5m!w<&k!w<%[Q29!&S}$!u#&<!w<&[!w<6!sb$7!sU,!s2%!w<&m!w<+\O!x}/4f=!tT5nO!#L:7VO1fW!sb$!tk$]Q29!&^P$!tk&=!tk&]!tk6!sy$7!sU,!s2%!tk&n!v\0!#GfWXO1fY!tj%fnO5S7^!y;9?O3S7!$VZ$4!&`:$!y;1m!y;%?!uM-!sL$6!sF/!y;+`!y;0!wG&?!uZ-!sb&!sF-!y;>!t_2!wR%q!wR9YO1fZ!wR,aQ29!&aO$!u'&@!wR&a!wR6!sy$7!sU,!s2%!wR&q!ts&S7b!s^-!t_-r!t_9ZO1f[!t_,cQ29fA!t_-A!t_&c!t_6!%UL%A!t_-AO1Q!%U=$!x}X\O1f]!wj%dO1frO5S7e!y$9CO3S7f!y$&C!y$421!y$%C!uB-C!y$-!sF%!y$+g!y$/2!#Hp%C!uO-C!y$-!sF%!y$>!w=-t!w=%7!#]R$7h!tb:7h!v~6u!tU%D!tU-D!x_+u!tR-g021<S7i!#74ElO1fuO5S7j!vu9FO3S7k!vu&F!vu54!vu%F!u9-F!vu/4!vu0l!vu04!uF%F!uF-F!vu/4!vu<fAg021VS7m!yaL^O1f_!sj$1ftO5S7nQ2!zj%!ug/AfEO3S7!&q&$4!$cY$!ug13!ug%E!x-%p!uj&E!uj/3!uj+S7qO2S7r!um03!um%!sh&s!up&E!up/3!up+S7tO2S7uO2S7vO2S7wO2f=Q7mQ7oQ7wf9Q7m!tx'7vf5!s@$rQ7u!s/$pQ7q!#}_/vO!#}_8!#qo%!#}_,7xO!#`;&_Q7xO3S7yeS7zQ7y!#}b;a!uI%{Q3ZQ!#q=%!#k50cO!#}V3S7|!#}Y5d!#}Y4S7}!#}\;dO!#}\3S7~!w<'!$4^$nO1S80O2S81Q1IQ80!$gi$82!xJ,9!xJ%K!u=$83fN!se,!ye3e!%un$!#5~%84!#}39f!%u:$O2O!$i$%85!td,6oO2S86Q1IQ6o!$g9$87!t\,=!t\%O!t0%8fS!t\'!#7\4i!%q+%!t\&9!#|]9j!%q:$!t\%!t=$:!vB-!#{%4k!%qG%2O1S8;O2S8<!vY$;!sd&=!t{,A!t{%!&Fp$8>f!&F8'mQ75!s;%?!#|79nO1fo!td0@Q1FQ!&AO$p!xV0o!z[&8A!tH,!$zl%W!t3%B!$k?&frO2S8CQ1Ifs!sj/!&=l$O2S8D!y6/!}+&O2S8E!#{-'!~$%!w}$!~`-I!t?%[!sT%G!wF$!sn0!uf&H!sn,!'#J&S8!&0\+!#h]$27!sS%J!#z}'27!u~+K!tC,M!tC%_!sT%L!vV$!sn09!s@%M!sn,:!sn+N!xT/p+02!#tT$8O!#zq'2;!sS+P!tC,Q!tC%!#Rg$8Q!u@$!sn0=!s@%R!sn,>!sn+!$;|'Gp+02SO2S8T!#zo%S!$nd$8U!t9,!$D3%g!sw%Vp+02N!sd,UO2S8W!sd&V!sd&Xp+025!$oM$8!#I^$!#{[+2CO!#{[C2!&ji=!sE-!#{[?2!&joLp!zk%f!uX$ZO!#{[-8ZO2S8[O!#{[/8[!tk,lQ8[O!#{[88!&K/%!$oV>8\Q!#{H92EO!#{H,S8]!$lk,!#{QGQ!&G_'6s!s+$tQ6uO3S8^!s=3!#{M%3O2S8_O3S8`Q!&Gr&S8a!#{TO!s+$6wf3!#{1%6O2O4f6!#{hB!&G`%6!#|C+6!#{c0S8b!$rTY!&Dp@}Q!#ze'1=O2S8c!#zs&:O2S8dO3S8e!&@I/!#xd:8O6S8f!#|Kb9Q42Q8d!#y{&8g!su`8cQ48!u[&47Q6|O3S8h!t'+i!t'C!#|X[!#|'<9O6O7S8j!#{4g!s+$Yi2f4__x!&?I$!&^%$C!s+$U!|A<!#3`&f4f5O2S8kf1O!zk$Q4!$P\%f6!&CF$5O2O3S8lQ7!~_$4Gf;O2S8mQ!#{Def!#{J$!s+$U!#{P%5Q!#WL&6!#F6'1!#t,%!#=612FO1p+01H!#>G&nO2S8o!#Kf%Q8n!sd0!sW&!#6J,!t7&!#85$[O1fYfLp+01ap+024p+02TO=!#|$4!vy$Z!s+$[!#xoA\!s+$]!sLB^!s+$_!sLB`!s+$!#{K~!#{K~!#{K%!#{@$!#{5$!#{+$Q!#I/47{Q7|Q7}Q!#GO$81Q!#G1&fK!#L<-9O!#L<'8pfNQ84Q!#FC$86Q!#F,&fO!sX/=!sX-qfSQ89Q!#E?$8<Q!#Db&!&`g$6!#Dl-!sX&rf[Q8?Q!#D3'!#Cr&!&`1$6!#C|-!sX&sfqQ8CQ!#CW$8EQ!#C3&!&4F$6!#C=-!sX&t!#C;$8HQ!#Bo$8JQ!#BK&!#|s$6!#BU-!s[&u!#BS$8MQ!#B/$8OQ!#Ac&!#qU$6!#Am-!s[&vp+026Q8RQ!#AG$8TQ!#A,&!%b_$6!#A7-!s[&wp+02NQ8WQ8XQ8YQ!#=U$!#=2_u!s/&8_Q3jO3S8xO3S8y!$9<5S8z!#<i'!#;U[8f!&TWF!#9%$8e!&XU%79O2S8{!$75'!#;+a8dQ42Q!$9E'S8|!#;+l@!#;+%}!t'+~!#;+d!#:M,!v[L4@!v[&!yR$!vX'S90!#;5b!s+$!#;,Jf6!$7R%6Q8k!#]P,5f6Q72O2S91!#;6-!$7_%S92Q73Q8mQ15f5Q16f6!{i'93!#;=y8o!#:/%!#:YH!#:R%!sZ&fYf{!#:Y~!#:Y~!#:Y~!#:Y~dO4Q7mQ7sQ7t!#:dM!#_-$9O1Q17!#Zo$!#:Y7!sM%=!sM%O!sM$!#:N6!sM%A!sM%S!sM$!#:C6!sM%!%RA%W!sM$!#:86!sM%I!sM%[O!$P@%!#:,6!sP%M!sP%_!sP'!#9z6!sP%Q!sP%c!sP&!#9o7!sP%!$pG%g!sP'!#9dH!#9^1!#9L+`!#9L$94!#O,CqQ12f!~A$5f!#OB1s!&o[-f4Q!&o<$S96!#NRw!$I}&1!'L>$9!&ga0Q4>!#9ua97Q48!%BW+!#LQY4<Q70O7S98!#L93!#7~W!#7r=FQ15f3f1O2f4!#fz'4!&2I$FQ4Ef7O2S99!sL%4O2S9:!#fA%9;!#7BK!#762!#zr&!#v[&!'86&O2!s7/!#Z7+!#{f&!#7?%fXp+01`!#71$9!#71~!#71~!#71~!#71n!#6~O!#Jd&!#70,!xF$!#7-9!#Ja&!#78,!sU%!#768!#J^&!#7@,!sU%!#7>8!#J[&!#7H,!sU%!#7F8!#JX&!#7P,!sU$!#7N<!#JU&!#7X,!sX+!#7V8!#JR&!#7`,!sX'!#7^9!#JO&!#7h,!sX+!#7fQ8yQ3lO2S9<!#Io,9=!#7S'!#6r[4>!#F:L97!&{F&AO2S9>!#Ioj!#6x%!&xT'9!&zUC!#6\,!#HHN!u%-S9@!#7<yf4!#H&&f3!#{U'!#7D'2O3S9AQ!#7=%Q16f4!y+'!#G[P!#7?4!#6|'7!%Mu&!#777!#70%!sM&!#77~!#77~!#77~!#77|!#i+$!s$%i2g2O!+Fq$gi2h2Q!s2%h!t&21!tP2Li2i2R!sR%i!sR+1!sR;j2F!sR%j!sREk3H!+HR%k!sSC!s+$3!sL7!$Mp$!sF$!%p'$4f0O1Q11Q7>!$M^0B!s+$!$MQ2!$S>&2O1Q7D!$S>-!sH$!'Hl/!$Lp=7E!$TI'!$LD27G!sz,3!{y'1a!s}5!$KC37H!s{,!$Jo2!u-'4O1Q7J!u-/!$/]%!&xb/!sz-KQ2=f1!&g309B!t4&!$Io2!t4'5O1Q7M!t4/!sH$7ff!t4,!v47O!u7,!$HS17Q!sr,7!v4+e!v4;!su+=f3!u22C!t/&!$GS2!u2'8O1Q7S!u2/!sH$!&uX/!sg$!$Fe2!sg'9O1Q7U!sg/!#PF%j!sg'!uq7W!uq,!$ED17Y!sp,;!uq+i!uq:!$D63!te'<O1Q7[!te/!sH$!#74$3!xd+!$CA+!s_'=O1Q7]!s_/!#R?%n!s_%!uD7^!uD,!$AM17!+2g'!+Fs&p!$@S$!x79!$@L+!t]'@O1Q7a!t]/@!t]%q!t]'!sS-AO1Q7c!sS/!#S|%!%l;%!u05e!u0,!$=U17g!sl,C!u0'21!zA>!tQ$CO1Q7h!tQ/!%zr$fu!tQ$!$;]47j!tQ,!$;117l!sl,F!tQ+4!tQ5fAQ!$:''7nQ2=fA!{m2D!t0&!$9R17r!t0,E!t0+3!sZ%EO2S9FO2S9G!$8E,9G!$8E/9F!$8E'9E!$8E+!#IbI83!#IG488!#I+48>!#Hi48B!#HN4!$/w&!#H31!$-q&!#Gp1!$,k&!#GU1!$+o&!#G:6!vJ$!s%1!#W}2!$$@'hO3Q!$$%>!#j>D!$zCE8e!#UyI!#}=D!#|Z~~Q8fO7S9HQ!#|Bl!s+$!#h3&!#h&8RQ12f1Q8kO3Q4JQ!#{i-:O2S9I!#{im!#F{$!#zpg<!#Fy~!#Fy~!#Fy~!#Fyn!#4NK!#zR5!#z46!#yn6!#yP6!#y29!#xl9!#xN9!#x0>!{k6!#w8O!#QwC!#3xN!#v1C!#uNf!#3Y,!#tfq!#3Y=0!#3Y$91Q!#t4$9IQ!#s{l!#3OKp!#sfC!#3O~!#3O~!#3O~!#3OoO4!#c]K!#BF&K!#BF'9O1O!#A75!sP+O!sP+=!sP$!#cS4!sP'!#YC+A!sP$!#cN4!sP'W!sP+E!sP$!#cI4!sP'[!sP+IO1O3!#4g7!sS+_!sS+M!sS'!#c?4!sS'c!sS+Q!sS&!#c:5!sS'g!sS+U!sS'!#5QE!#Bs$9<!#B|28^Q!#sm5!#Bs,!#cBD!#5yE9!#qnJ!#b;D!'^4-!tGE!#c=,J!#b0_!#5R2!#5L$f3O3Q9AQ!#r0$6O2S9!xr&f3f4O3!#alR!#af%7!#aPQ8!#5+~!#5+~!#5+~!#5+p!s$'!sn$g!s+$!#aBC!s+$i!sLHj!sLHk!sLH!#a/Q12Q2AQ5Q!sB-!$G|$4!sn%S9L!sG/i2l1sn0112901!%0r$l!s'$2012l!%iQ$1O1i2m2i!vt%m!s+$e!$T756VO3fBO6i2n4Hrv!#Tk$ni2o4Hrb!s4%o!uC7!ui/i2p4Hro!sT%p!sT?2!sT$q4Hts!sT%qi2r3Hb!%CI$r!vzCi2s3Hk!s`%s!sSEt4Heq!sT%t!sT?212X!s+$1i2u3Hyr!s3$u!%@U3E!$J$/fl!&`='l!%q0$!s$$4S9M!$r9E!&<g<!$hg%GO!&=l5nO!$hd1O2O3fEO5S9N!%lKK!&Ws$!%9n3!&Wa$S9O!sS&!#5Y$!#[p%!%9_2!&WR-S9!+,]@9N!%=[;9O!#<C+!%9P+D!#\<+S9!+-:Qe!&b$%lO1O1g022!&SI:5\Q5]!s/$^!uN$!&b6+O2fdQ5_Q!&Rj$5aQ5b!s/$c!sN&s!sN,iQ5dQ!&R3$5fQ5g!s/$h!sN&w!sN,qQ5iQ!&QT$5kQ5l!s/$m!sN&{!sN+p+01JQ5nQ5oQ5pQ!&Mk&!#;@+!#>x'6v!$3\A!$Zx%!s632Q95!%W[c!#x}%0Q47O3Q42Q44!$22`5u!s@<!&N[;5O6S9R!#|IF!#@=,!'vD`3!s2$^O2!#}l'!#@^Q!#{\%i2v4__p!#5K$v!xR315Q16!#4]$!$eA%Ff3!}J'!&PB%!$4A%O2!s>23O2S9Sf!+S1%4!$4o$!ys'!#A?D!#{y%!s+$v!#A?$5xQ5y!&P{6fff1p+01O!#A1/!&ND~!&ND_!#?C-O2O6Q4ifCO1g023Pp,1NfCfEfPO4O6!&vd0!&rF7lfE!&rFE9M!s2&!&n{-lO!'$<3EO1Q4`fE!&r-Q!#6h51!&qb@!&j3$!&qbV!#:5%4i!t{%j!#:&&1!#9x+!sz&!ub/nO!&q_3E!&q_3E!&q_TS9T!#;3+!#9sBT!#9s$!#9>S!sS$R!&nO%1020101f=O1!yY$S!uX&jO!&:S$f0O6!s9/bO2f5O6i2w3H6!#F/$wi2x2_!'{5$x!#@JDy3H1!#D2$y!#@IBi2z4Ets!&m<$!,Y4$!#E\$z!u:%!sfB8!'eP%Z!#;x%4nfZfY!|2$1_!s?/6P!s?,!|1$!'t-'f3fZ!'szI\O1f3O5S9U!#@>G!&hh$!%S'9!sC%!%/r&9V!#5c&!%7p'!#@D2!%7a&O!#v%/!yL7U!#@A<V!#@A2!#xE&!s|2!y{Gi2{3Ef!yj%{i2|2!s2&|i2}3Es!s3%}i2~2!s2&~i302!zC%30i312Q1pB0131i322B!s2%2!ytD332R!sR%3!ysD342F!t>%4Q3Tg0281fKfJ!xu$2!+Qv3K!%XX$g029T!xi3!sB&O6!+Yi,`fKO4g02;2!ya'!s8$O6i352Hy!tr$5i363H!#J}$36!#KSC373Ho!uT%7!sSE83H!#LU$38!#L#AX!sY$!#;#$!&Q/$]Q2}!&I-%!$yx$h!&w5%!+oM%Q6[Q2xQ24fTfSf>fQfPfOfDf!&r,<!%?a%I!s2&!&#M,!#~t$E!+HR$f!%#['s!+kW&!sY$CO!+J<5D!sG+!s2$!%}U,!#|M$E!~?$2f;!sY,F!sY-GO!%~Z4!+`d$!%$r$fH!sz1I!sz%^!sz$C!sY,J!sY-K!sz3f`!sB$f`!%~#,fM!sp%b!sp$!%/e%fb!sO%c!sO&2!#G?2!$fe18_!$|A%!#GU@!$T%-!#GP%3!$St'W!%x0d!+@kL!$RT<!t4A0!#HV/!t6FA!#{<3!#_}L!w>,15!+=l&FQ9S!$BQ%D!#Ep$5!%tU%Q!$Ru&!#_k@f0!%sL/!+-q,fSf_faO!&jL$D!tQ$!#E8~!#E8^M!s+$N!%oj/!#5@$Sf>!+h'I@O1fVO5S9X!%k|KU!vJ%@O1O2S9Y!#;x99Y!%G&5!&OW>f!&OTQ9X!%kuH9YO!%ku4!&O`[Q2z!%p'G!w+1CO1fYO5S9Z!w+LX!w+%C!w+%[!w+;!%W&6X!w+?X!w+>S9\!w/7Z!w/J[!w/6X!w/7S9]!%o~e!w%1DO1fZO5S9!%Vr+S9_Q!#Cu>!&PV>f!&PS/9!%Vb+f!&PP>f!&PM&S9aO!{,J!$>:$S9b!tz79`!vp4!&PP[pB!%ol+!xW2!vG%!%o_>!uO$!#=v%S9cQ!%oc89!%VW6!vO&!%oc2!v@7!xXHEO1f[O5S9d!|[0!%oU:!+#5$!%oR9!sC%!xU+!'2P'7!+$&$!%oL9!sC%!|S:!$K+'!,$O$!%nj>[!vs%F!vs%fQ!%ni89f!vs6!#rx%!%ni2!,$H0!vd?G!&$o%9g!%nh/!%n[>\!t}%G!t}%hQ!%n_89!%XK6!sa$!%n_:\!vl4!xvHIO1f_O5S9i!xv1!%nN9!'xe$!%nK9!sC%!xv+!'7A'7!+$Q$!%nE9!sC%!xv>!~@%i!%nB/!%n5>!$-i$!#F=$S9kQ!%n989k!w$6!$[r%!%n923D!vt/!$NE5!tL-`!tL%!%SG$9lQ!%n'89l!tL6!%~a%!%n'8!%~^2!xLHM!%xV%9m!xL1!%mr9!'yJ$!%mo9!sC%!xL+n!u-,!&+t%!%mi2!&+e8!$P=6!v]-c!v]%N!v]%oQ!%mL89o!v]6!%~^%!%mL2!%~^+!tD&!%m=5d!tD%!%Vf$9pQ!%l}89p!tD6!sa$!%l}:d!w{0!wyHQO1fgO5S9q!wy1!%lX9!'rA$!%lU9!sC%!wy+!%_j+!%{2&!%lO27!+Tj7f!%l@:g!vU%R!vU%sQ!%l$89s!vU6!$0_$!%l$9g!vU2!tD1!+N9-S9tQ!%ke89t!tD6!sa$!%ke4!tD%h!tD-!wqHUO1fkO5S9u!wq1!%kI9!#bG$!%kF9!sC%!wq+v!u&,!%yy%!%k@27!'PJ9!vI0!%{A$fU!vI%w!tL:9w!vI6k!tE%!%k08k!vI/!%k'8!vI1X!%t{%9!+6P0!%ju:!$Kc%!%jr8f!%th/9y!u&,!%te%!%jl2!%xw+!vI,!$WS-!t}5WO1fmO5S9z!%j@/!%j3:fl!t}%!%iF$9{!s<&!%j0'!sF%!%7}%|O2S9}!u',l!u'%!sb&~!s<&!%j&'!sF%!w2$S:0O2S:1O2S:!s5$3!$X`,:3!$X`/:2!$X`$9}Q:1!s/${Q9|!#]];Y!tL$:!%fB%!#I-$kO2S:5!uB&o!uX%H!sN%6fO!sb,!%a<$:7!sb&\!sb+8!t1-lf]!sM%!%eo%!+Hq$jO2S::!t1&!+<4%L!sN%;fT!sb,!%a&$:<!sb&`!sb+=!t1-mf!%kC$:>!#]K%!&]{&S:?!t1&w!t1%P!sN%@f\!sb,!%`p$:A!sb&d!sb+B!t1+fyO2S:CQ1Ify!%_g$:D!t#&{!t#%T!sk%Eft!sX&{O2S:FQ1If|!sX&G!$ux5!$zT,!%[05t!%2r/!%Zt>4Q3sO4O4S:H!%36v8h!%2~q!%Y{$6|!$>m&:I!suC!&Tw,!%2b~Q16f0f3O2S:J!%2l+HQ!%2D]!#W4&!%Vk,@!#7D$j!yK%K!%VM&!s9%!$ZK0X!s,$!s[&fDf:fx!$z9+!#_D~!#_Dh!#3~2:4Q!#3`'H!#5|'o!#5|+:LfOQ:7Q!#3J$:9Q!#3+'LO1Q4!}?$MfTQ:<Q!~b%:>Q!~D+!+jc+w!sx-Nf\Q:AQ!~-%:CQ!}r+T!sU+{!sU-OftQ:FQ!}f$!y70!#i/46v!%PP4:P!~1+!}C\!%,_N8}Q!%PEl6|Q!&_H-!#ixY6~!t4By!#ix:!$Y9$S:Q!$JXk!%,Y,!$0z$!~:$R!%Nf/4!,#%$FQ4E!s5$!#j5+!%,l&!y2%!~a/S:S!$K%J5Q:K!~%&!~C9!~q'!sJ%fDflfx!$0y+!#ja~!#jai4Q7mQ9~Q:0!~N<17!~D$17!#?0$!~C8!+Rv+L!sJ$!~D717!~:$17!#=b$!~9817!~/$17!#=,$!~-5!'c=3!#s`,!#<R&S:T!}t[BQ5u!{;-4B!$9-O!{$,F!#qj$1!'al$Q15f1f!zE/!$7x1!z&%!#hs&!%;q%!#9b$A!{6%!#iS&!#9E&C!'_=+!#9A~!#9A~!uh%H!#G['o!ue+!yy;LO1Q4{!yu=P!sr+w!sr,!y}:T!sR+{!sR,!z,D!yp\5uQ9@!#6,-@!yp[f2!%<G'!#RZ-5f1!+j2$!s9%!z$C!yv+7!#53&!s92!yx~!yxv!%9H-!s^$!$VxX!%85>j!sLH!%9%w9]!#ns0bQ1!%9%A9!%-J/!sH$!#pO7!#qN6d!%9%;9e!sz,!&=e%ZO!%-U9!#lx$!}Y$!%8s?9fO!%8s4!,l\/!ti-gQ!%8aG9!%/m/!%8a%\!sz,!ul7i!%8a;9j!sr,!%8a$f^O!%1C<!sr$!%8LG9kO!%8L4_!tu/!%8LA9lO!%8L4!&fp'!u\7m!%8L;9n!sp,!%8L$!&ka8!%8IB9oO!%8I4!%@;'!s_&!%8I69pO!%8I4!$k'$!uA8q!%8I;9!%3b,!-X>%f!ww;!%8F89sO!%8F4g!tZ'!sS-AO1Q9tO!%8F4h!#\n$!u,5u!%8F;9v!sl,!+FT%j!y~>!%8C'9wO!%8C4k!tN$!#`u49x!%8C;9y!sl,!%8C$f!%;u5!#_k-9zQ!%8-:9}!ss,!%h$%lO1O3S:UO2S:VO2S:W!#^I-W!#^I0V!#^I+U!#^I;!#?-$:6!#>n4:;!#>b4:@!#>J4:E!#PAI8^Q8x!$:?<!#P>D!%6PFh!#N{I!#YjD!&3@=>!#F^1!$rJr1Q:JO3Q1HQ9K!$9KI!#N52O!#YFK8!#G'~!#G'~!#G'&!#Y'6!#Xt6!#XY6!#X>+!wM0!#WmO!%1,F}!zU3!#U;V!y@60Q:RO3Q!#T=Bf0!#T$K7!#F0~!#F0r!#M+9!#64&!'~W%oO1O3!#M#5!sM'!'wo%s!sM$!#M-4!sM'!'qn%w!sM$!#M%4!sM'T!sM%{!sM$!#5p6!#5m'94!#5b:!$HYD9J!$H/\9R!#M\-J!#4lU!#4f1!zI%!%s6&9S!%sL,2f3!%$%3!za7!#4c&!%#k0!#Mc/fx!$G@~!$G@s!$}]~!$}]~!$}]B!$}90!$}4D!v,$!$}-%!sZ$!$VX%!$bP10f=O!$`h$!#:/$S!$Jw+!-Xb%Of:!$JwI<O1fRO5S:X!$_bH!&WT%!$Bk8!&=&+O2S:!&xd+f!&&Q%!$Bk8!%r4+!s$,!w1%!#HY7:!$Jo<:!%\B,!$Be%QO!$BeYei393HrvpB0139i3:3Hrb!s3$:!y>Ci3;3Hro!sS$;!yE7!sS'2!sS$<2HrpB213<i3=1h!s1$=!xm%i3>2H!tD%>!so?!tD%?2Hk!sR$?!sRE@3Heq!sS$@!tpBXi3A5Hroot!th$Ai3B2Hi!sa$Bi3C3H15!s3$Ci3D4Hout!s4$Di3E1R!s1$Ei3F1F!s1$!s+$2!'Ft$l!s+$:o").
Qed.

(** One trip. *)
Lemma ft_trip : forall f s, frel N f s -> rng s -> RIF.f_out s + 258 <= N ->
  match RIF.if_body c s with
  | RIF.BodyOk s' => exists f', IF.fast_trip x sS f = IF.FCont f' /\ frel N f' s' /\ rng s'
       /\ Q s <= Q s' <= Q s + 48 /\ RIF.f_out s <= RIF.f_out s' <= RIF.f_out s + 258
  | RIF.BodyEob s' => exists f', IF.fast_trip x sS f = IF.FBreak f' IS.TYPE None /\ frel N f' s' /\ rng s'
       /\ Q s <= Q s' <= Q s + 48 /\ RIF.f_out s' = RIF.f_out s
  | _ => True end.
Proof.
  intros f s F R Hout.
  rewrite fk_body_eq, fk_trip_eq.
  destruct (ft_refill f s F R) as (F0 & R0 & B0 & Q0 & O0 & _).
  remember (RIF.if_refill15 c s) as s0 eqn:Es0. remember (IF.fpull2_if x f) as f0 eqn:Ef0.
  rewrite (fr_hold _ _ _ F0), (xr_lmask _ _ _ _ X), (xr_flmask _ _ _ _ X).
  pose proof (proj1 (xr_lview _ _ _ _ X)) as Hroot.
  set (i := Z.land (RIF.f_hold s0) (Z.shiftl 1 (IS.is_lenbits sS) - 1)) in *.
  assert (Hi : 0 <= i < 2 ^ IS.is_lenbits sS) by (apply fk_low_range; lia).
  destruct (fk_view_at _ _ _ _ i (xr_lview _ _ _ _ X) (xr_lx _ _ _ _ X) Hi) as (Heq & _ & _ & _).
  rewrite Heq.
  pose proof (ft_len_root f0 s0 i F0 R0 ltac:(lia) B0 Hi) as T.
  destruct (RIF.if_dolen RIF.tbl_fuel c s0 (RIF.f_lcode c i)) as [s'|s'|s' m|]; try exact I;
    destruct T as (f' & Hf' & F' & R' & Q' & O'); exists f';
    conjs; try first [exact Hf' | exact F' | exact R' | lia].
Qed.

End Trip.
