(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout FillWinMem TreeMem BitsModel BitsModel2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BitsLib () := KReplay.lz_vm "##VnI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tM/!to24list00C9!tOU2E18DSLayout:dsl_arraysC56Stdlib6ZArith6BinInt1Z2le!wV>Z01!s`<3add!tpc8dsl_SIZE!t4=pow!to@2!sa<6of_natC!xu<length!wL25Logic2or!zg?!y|,1!se83and!x-\6MemRel5cellsK!u4;3nat!{o/!sE71C!{%f6ZIface7arr_getC!{|s?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4v;!t,%coun!z]u7ds_heap!t#t8ds_depthC8!t$U7CatExec6wbytes!#3pY:SymEx2Expr2zwK!#4x;1!#4x`Acells_write_otherC4!#7Z%9micromega;ZifyClasses;rew_iff_rev!sQB5mkrelC!u178!sh%fl!siEappI!#6H?0!v;82eq01K!#=\@1I!tL5:ZM!tW,Arith!vr$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#@J<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!yo4!sF3!#?F82eq!wh8!tZ-=!tZ0C!yQ<4find!#Az24Znat5Nat2Z9is_nonneg!#BG;>pow_po!sND2lt!uD84True00!s^<:pow!t&&!|/@2!{iF8!ydE!#B3<!#JW&2!skE3!sIE7!sIE5!#G><mul!v'@3!v'F6!sJF5!sJF3!#8n`@cell!#8m-!#6QA!wE7!#6Q:2!~yD5Psatz!v&8!sO85!sOK7!sOK!uFO1!#:kA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u8D3Op205!t<B8or_morph!u2Ceq_iff!v+N3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section WithImage.
Variable segs : list Segment.
Variables AL AD AB : Z.
Local Abbreviation dscal := (dsl_scalars segs AL AD AB).
Local Abbreviation darr := (dsl_arrays segs).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma arrays_write_scalar : forall m S s (b : Z) bs,
  dsl_arrays segs m S s -> 0 <= S -> S + dsl_SIZE <= 2 ^ 64 -> 0 <= b ->
  b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= S + 212 \/ S + 5884 <= b) ->
  dsl_arrays segs (wbytes m (zw b) bs) S s.
Proof.
  intros m S s b bs H HS0 HS1 Hb0 Hb1 Hd. unfold dsl_SIZE in *.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). unfold dsl_arrays.
  repeat split;
    (eapply cells_write_other; [eassumption | cbn; lia | lia | lia | cbn; lia | lia | lia]).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Rel.
Variables (F : franges) (mem0 : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z).
Local Abbreviation PB := (p_pending_buf p).

Definition BR (m : word -> option byte) (s : deflate_state) : Prop :=
  dscal m S p s
  /\ darr m S s
  /\ tree_lens s
  /\ cells segs m PB 1 1 PBL (arr_get (ds_pending_buf s))
  /\ arr_len (ds_pending_buf s) = PBL
  /\ agree_out F mem0 m
  /\ mapped m S dsl_SIZE /\ mapped m PB PBL
  /\ (forall x, mem0 x <> None -> m x <> None).

Definition BRx (m : word -> option byte) (s : deflate_state) : Prop :=
  exists j, BR m (set_bi_buf s j).

(* [comment removed for export] *)
Definition BRH : Prop :=
  (0 <= S /\ S + dsl_SIZE <= 2 ^ 63) /\ (0 <= PB /\ PB + PBL <= 2 ^ 63) /\ (S + dsl_SIZE <= PB \/ PB + PBL <= S)
  /\ sub_franges F (S + 40) 8 /\ sub_franges F (S + 5936) 2 /\ sub_franges F (S + 5940) 4 /\ sub_franges F PB PBL.
Hypothesis HL : BRH.

Lemma BR_init : forall s,
  dscal mem0 S p s -> darr mem0 S s -> tree_lens s -> dsl_pendA segs mem0 p s ->
  arr_len (ds_pending_buf s) = PBL -> mapped mem0 S dsl_SIZE -> mapped mem0 PB PBL -> BR mem0 s.
Proof.
  intros s A B C D E G H. unfold BR, dsl_pendA in *. rewrite E in D.
  repeat (split; [assumption|]). split; [apply agree_out_refl|]. split; [assumption|]. split; [assumption|]. auto.
Qed.

(* [comment removed for export] *)

Lemma BR_eqst : forall m s1 s2, BR m s1 -> s1 = s2 -> BR m s2.
Proof. intros m s1 s2 H <-. exact H. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma BR_out : forall m s, BR m s ->
  dscal m S p s /\ darr m S s /\ tree_lens s /\ dsl_pendA segs m p s /\ agree_out F mem0 m
  /\ mapped m S dsl_SIZE /\ mapped m PB PBL /\ (forall x, mem0 x <> None -> m x <> None).
Proof.
  intros m s (A & B & C & D & E & G & H & I & J). unfold dsl_pendA. rewrite E. tauto.
Qed.

(* [comment removed for export] *)
Lemma BR_cells : forall m s, BR m s ->
  cell segs m (S + 40) 8 (ds_pending s) /\ cell segs m (S + 16) 8 PB
  /\ cell segs m (S + 5936) 2 (ds_bi_buf s) /\ cell segs m (S + 5940) 4 (ds_bi_valid s)
  /\ cells segs m PB 1 1 PBL (arr_get (ds_pending_buf s)).
Proof.
  intros m s (A & _ & _ & D & _).
  split; [exact (dsl_pending _ _ _ _ _ _ _ _ A)|]. split; [exact (dsl_pending_buf _ _ _ _ _ _ _ _ A)|].
  split; [exact (dsl_bi_buf _ _ _ _ _ _ _ _ A)|]. split; [exact (dsl_bi_valid _ _ _ _ _ _ _ _ A)|]. exact D.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Lemma BR_st_pending : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 v)) (set_pending s v).
Proof.
  intros m s v (A & B & C & D & E & G & H & I & J).
  destruct HL as (HS & HPB & Hdisj & HF40 & HF5936 & HF5940 & HFPB). unfold BR, dsl_SIZE in *.
  split; [apply dsl_upd_pending; unfold dsl_SIZE; try lia; exact A|].
  split; [apply arrays_write_scalar; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|].
  split; [exact C|].
  split; [change (ds_pending_buf (set_pending s v)) with (ds_pending_buf s); other9 D|].
  split; [exact E|].
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | exact HF40]|].
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

Lemma BR_st_bi_buf : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 5936)) (Z_to_le_bytes 2 v)) (set_bi_buf s (v mod 2 ^ 16)).
Proof.
  intros m s v (A & B & C & D & E & G & H & I & J).
  destruct HL as (HS & HPB & Hdisj & HF40 & HF5936 & HF5940 & HFPB). unfold BR, dsl_SIZE in *.
  split.
  { rewrite <- (SymExec.Z_to_le_bytes_mod 2 v). change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16).
    apply dsl_upd_bi_buf; unfold dsl_SIZE; try lia; exact A. }
  split; [apply arrays_write_scalar; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|].
  split; [exact C|].
  split; [change (ds_pending_buf (set_bi_buf s ?a)) with (ds_pending_buf s); other9 D|].
  split; [exact E|].
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | exact HF5936]|].
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

Lemma BR_st_bi_valid : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 5940)) (Z_to_le_bytes 4 v)) (set_bi_valid s v).
Proof.
  intros m s v (A & B & C & D & E & G & H & I & J).
  destruct HL as (HS & HPB & Hdisj & HF40 & HF5936 & HF5940 & HFPB). unfold BR, dsl_SIZE in *.
  split; [apply dsl_upd_bi_valid; unfold dsl_SIZE; try lia; exact A|].
  split; [apply arrays_write_scalar; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|].
  split; [exact C|].
  split; [change (ds_pending_buf (set_bi_valid s v)) with (ds_pending_buf s); other9 D|].
  split; [exact E|].
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | exact HF5940]|].
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

(* 1.4 (unit-d, shared step 5): bi_used (int, 5944) is a junk range of the layout (DSLayout.dsl_upd_bi_used). A store
   there keeps BR and the model state when the frame covers it; bi_windup writes it inline at 1.4. *)
Lemma BR_st_bi_used : forall m s v,
  sub_franges F (S + 5944) 4 ->
  BR m s -> BR (wbytes m (zw (S + 5944)) (Z_to_le_bytes 4 v)) s.
Proof.
  intros m s v HF5944 (A & B & C & D & E & G & H & I & J).
  destruct HL as (HS & HPB & Hdisj & HF40 & HF5936 & HF5940 & HFPB). unfold BR, dsl_SIZE in *.
  split; [apply dsl_upd_bi_used; unfold dsl_SIZE; try lia; exact A|].
  split; [apply arrays_write_scalar; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|].
  split; [exact C|].
  split; [other9 D|].
  split; [exact E|].
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | exact HF5944]|].
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

Lemma BR_st_pb : forall m s (a i c : Z),
  BR m s -> a = PB + i -> 0 <= i < PBL ->
  BR (wbytes m (zw a) (Z_to_le_bytes 1 c)) (set_pending_buf s (arr_set (ds_pending_buf s) i (wrap8 c))).
Proof.
  intros m s a i c (A & B & C & D & E & G & H & I & J) -> Hi.
  destruct HL as (HS & HPB & Hdisj & HF40 & HF5936 & HF5940 & HFPB). unfold BR, dsl_SIZE in *.
  split.
  { apply (proj2 (scalars_set_pending_buf _ _ _ _ _ _ _ _ _)).
    apply dsl_scalars_frame; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia). exact A. }
  split.
  { change (dsl_arrays segs ?M S (set_pending_buf s ?x)) with (dsl_arrays segs M S s).
    apply arrays_write_other; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia). exact B. }
  split; [unfold tree_lens in *; cbn; exact C|].
  split.
  { change (ds_pending_buf (set_pending_buf s ?x)) with x.
    intros j Hj. rewrite arr_get_set. unfold arr_inb. rewrite E.
    pose proof (cells_write_cell segs m PB 1 1 PBL (arr_get (ds_pending_buf s)) i c D
                  ltac:(cbn; lia) Hi ltac:(lia) ltac:(lia) j Hj) as Hc0.
    cbn beta in Hc0. replace (PB + 1 * i) with (PB + i) in Hc0 by lia.
    destruct (Z.eqb_spec i j), (Z.eqb_spec j i), (Z.leb_spec 0 i), (Z.ltb_spec i PBL); cbn [andb]; subst; try lia;
      try exact Hc0.
    apply (proj1 (cell_mod segs _ _ 1 (wrap8 c))). apply (proj2 (cell_mod segs _ _ 1 c)) in Hc0.
    rewrite wrap8_mod'. change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8) in *.
    rewrite Z.mod_mod by lia. exact Hc0. }
  split; [change (ds_pending_buf (set_pending_buf s ?x)) with x; rewrite arr_len_set; exact E|].
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G |]|].
  { intros x Hx. apply HFPB. cbn in Hx. lia. }
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

(* [comment removed for export] *)
Lemma BR_st_other : forall m s (b : Z) bs,
  BR m s -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (S + dsl_SIZE <= b \/ b + Z.of_nat (length bs) <= S) ->
  (PB + PBL <= b \/ b + Z.of_nat (length bs) <= PB) ->
  sub_franges F b (Z.of_nat (length bs)) ->
  BR (wbytes m (zw b) bs) s.
Proof.
  intros m s b bs (A & B & C & D & E & G & H & I & J) Hb0 Hb1 HdS HdP HF.
  destruct HL as (HS & HPB & Hdisj & _). unfold BR, dsl_SIZE in *.
  split.
  { apply dsl_scalars_frame; unfold dsl_SIZE; try lia. exact A. }
  split; [apply arrays_write_other; unfold dsl_SIZE; try lia; exact B|].
  split; [exact C|].
  split.
  { destruct (Z_le_gt_dec PBL 0) as [Hz|Hz].
    - intros i Hi. lia.
    - apply cells_write_other; try (cbn; lia). exact D. }
  split; [exact E|].
  split; [apply agree_out_wbytes; try lia; [exact G | exact HF]|].
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

(* [comment removed for export] *)
Lemma BR_memcpy_pb : forall m s (i : Z) (off : Z) (n : nat) (bs : list byte),
  BR m s -> bs = fbytes (arr_get (ds_window s)) off n ->
  (forall j, off <= j < off + Z.of_nat n -> 0 <= arr_get (ds_window s) j < 256) ->
  0 <= i -> i + Z.of_nat n <= PBL ->
  BR (wbytes m (zw (PB + i)) bs)
     (set_pending_buf s (arr_blit (ds_pending_buf s) i (ds_window s) off (Z.of_nat n))).
Proof.
  intros m s i off n bs (A & B & C & D & E & G & H & I & J) Hbs Hwb Hi0 Hin.
  destruct HL as (HS & HPB & Hdisj & HF40 & HF5936 & HF5940 & HFPB). unfold BR, dsl_SIZE in *.
  assert (Hlen : length bs = n) by (subst bs; apply fbytes_length).
  split.
  { apply (proj2 (scalars_set_pending_buf _ _ _ _ _ _ _ _ _)).
    apply dsl_scalars_frame; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact A. }
  split.
  { change (dsl_arrays segs ?M S (set_pending_buf s ?x)) with (dsl_arrays segs M S s).
    apply arrays_write_other; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact B. }
  split; [unfold tree_lens in *; cbn; exact C|].
  split.
  { change (ds_pending_buf (set_pending_buf s ?x)) with x.
    pose proof (cells_wbytes_bytes segs m PB PBL (arr_get (ds_pending_buf s)) i bs D
                  ltac:(lia) ltac:(rewrite Hlen; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (cells_ext _ _ _ _ _ _ _ _ _ Hc). intros j Hj. cbn beta.
    rewrite arr_get_blit. unfold arr_inb. rewrite E, Hlen.
    destruct (Z.leb_spec i j), (Z.ltb_spec j (i + Z.of_nat n)), (Z.ltb_spec j (i + Z.max 0 (Z.of_nat n))),
      (Z.leb_spec 0 j), (Z.ltb_spec j PBL); cbn [andb]; try reflexivity; try lia.
    subst bs. rewrite fbytes_nth; [f_equal; lia | lia |].
    intros q Hq. apply Hwb. lia. }
  split; [change (ds_pending_buf (set_pending_buf s ?x)) with x; rewrite arr_len_blit; exact E|].
  split.
  { apply agree_out_wbytes; rewrite ?Hlen; try lia; [exact G|]. intros x Hx. apply HFPB. lia. }
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

End Rel.

(* [comment removed for export] *)
Lemma agree_out_via : forall F m0 m1 m2,
  agree_out F m0 m1 -> agree_out F m0 m2 -> agree_out F m1 m2.
Proof. intros F m0 m1 m2 H1 H2 x Hx. rewrite (H1 x Hx), (H2 x Hx). reflexivity. Qed.

(* [comment removed for export] *)
Lemma BR_weaken : forall F G mem0 S p PBL m s,
  BR F mem0 S p PBL m s -> (forall x, in_franges F x -> in_franges G x) -> BR G mem0 S p PBL m s.
Proof.
  intros F G mem0 S p PBL m s (A & B & C & D & E & Hag & H & I & J) HFG. unfold BR.
  repeat (split; [assumption|]). split; [eapply agree_out_weaken; [exact Hag | exact HFG]|]. tauto.
Qed.

(* [comment removed for export] *)
Lemma BR_rebase : forall F mem0 mem S p PBL m s0 s,
  BR F mem0 S p PBL mem s0 -> BR F mem S p PBL m s -> BR F mem0 S p PBL m s.
Proof.
  intros F mem0 mem S p PBL m s0 s (_ & _ & _ & _ & _ & Hag0 & _ & _ & J0) (A & B & C & D & E & Hag & H & I & J).
  unfold BR. repeat (split; [assumption|]).
  split; [eapply agree_out_trans; [exact Hag0 | exact Hag]|].
  split; [exact H|]. split; [exact I|]. intros x Hx. apply J. apply J0. exact Hx.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma arrays_write_gap : forall m S s (b : Z) bs,
  dsl_arrays segs m S s -> 0 <= S -> S + dsl_SIZE <= 2 ^ 64 -> 0 <= b ->
  b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= S + 212
   \/ (S + 2904 <= b /\ b + Z.of_nat (length bs) <= S + 2976)
   \/ (S + 5300 <= b /\ b + Z.of_nat (length bs) <= S + 5308)
   \/ S + 5881 <= b) ->
  dsl_arrays segs (wbytes m (zw b) bs) S s.
Proof.
  ltac2:(KReplay.run1z (kr_t_BitsLib ()) [] "#%oMp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q15!sB%9O1pB1000g002]S1:g003;Q!s-$4\S1;Q19!s`$5<S1<p,4segsf4f3f2O4g006GS1=g006cS1>f4O2S1?Q!s8$7AS1@f5g007^O2g008gg009DS1A!u+$!t|&BQ1AQ!tq%CO2S1DO2Q!si$Q!sd&9bS1Eg00:BS1FQ19f4O2O1O2Q1D!s}$:bS1G!sV&6Q1EQ!sL%5!sL%S1HQ1@f8Q!tD&2g00;<S1I!s4$!s++!t[$!s$%S1J!s/'KO2O2Q1Gg00;aS1L!t4&!ss,!se'!st2I!uW/MO1S1N!s2%O!t5,!s7%PO2f6O2!t#$H!t&62!t#1NO1S1Q!sc'R!sp/SO2!t|&Q!tw8I!tz72Q!tm%T!sp/U!s3/V!to?!st%!sV0W!tU'!tO-I!sV1!s%%!v%2O1S1X!t:%!sh'Lg00<<S1Y!z4':Q1@f9Q1KO2!s~$!{O$Zg00=@S1[Q1[g00=_S1\!su%]!tK-!tH/5!tF3^g00>>S1_!{]%?QS1`f8O1O2O7!vk$!tP4A!s{'!yA+aO2Q1ZQ1]Q1^Q!sp'A2S1b!spG2!wZ1!ty+4!t,'c!t|,d!s/'e!tA,!u^53!uY1f!tb+BSS1g!uTJ!t9+h!t9,!sp,D4S1i!uTJ!wF/!s5%T!to1j!s/'k!uL0cO1S1l!tA+EUS1m!u3J!sx+n!sx,!sp,G4S1o!spASO2Q1B!tX'6O1S1p!sf+HSS1q!xIM!xR/Q!up/!tq%r!tq&[!s%$]O1S1sO1S1t!yd/J0S1u!tA,!t>4W!{}&3O1!sm$\O1!se/KIS1v!se'!|t'!|z'!#8$&g00LcS1wf;g00MfS1xf8O1f7O3f:f9O4f5!tG-<Q1@f;!}F&!{b0Q1`f:!v:7!~t$<Q!|=6Q1bf;!sY?e!zB4Q1g!sYA!zu5Q1i!sYAk!yC4Q1m!sYA!yv5Q1o!sYA!yq-!yi&Q1q!sYA!y9'!y%,Q1u!sY,!sV4!x|?Q1v!s`'!xw3!tI/>Q1@f=!ws;<!t|7!sY'!ws9!sY@!ws9!sY@!ws9!sY@!ws9!sY@!ws9!sY@!ws9<!ws4!sV'!wsC<!ws5!}j,Q1wf?Q1xf<O1f;O3f>f=O4f0!t6-@Q1@f?!x8;>!uA7AQ1@f@!x8;?!sY?!x89!sY@!x89!sY@!x89!sY@!x89!sY@!x89?!x84!sV'!x8C?!x87!tG/BQ1@fA!w>;@!tz7!sY'!w>9!sY@!w>9!sY@!w>9!sY@!w>9!sY@!w>9@!w>4!sV'!w>C@!w>3!|N1CQ1xf@O1f?O3fBfA!|N2DQ1@fC!w[;B!u?7EQ1@fD!w[;C!sY?!w[9!sY@!w[9!sY@!w[9!sY@!w[9C!w[4!sV'!w[CC!w[5!tE/FQ1@fE!va;D!tx7!sY'!va9!sY@!va9!sY@!va9!sY@!va9D!va4!sV'!vaCD!va1!{<1GQ1xfDO1fCO3fFfE!{<2HQ1@fG!v~;F!u=7IQ1@fH!v~;G!sY?!v~9!sY@!v~9!sY@!v~9G!v~4!sV'!v~CG!v~3!tC/JQ1@fI!v+;H!tv7!sY'!v+9!sY@!v+9!sY@!v+9H!v+4!sV'!v+CH!v+/!z&1KQ1xfHO1fGO3fJfI!z&2LQ1@fK!vI;J!u;7MQ1@fL!vI;K!sY?!vI9!sY@!vI9K!vI4!sV'!vICK!vI1!tA/NQ1@fM!uO;L!tt7!sY'!uO9!sY@!uO9L!uO4!sV'!uOCL!uO,!xp1OQ1xfLO1fKO3fNfM!xp2PQ1@fO!ul;N!u97QQ1@fP!ul;O!sY?!ul9O!ul4!sV'!ulCO!ul/!t?/RQ1@fQ!tr;P!tr7!sY'!tr9P!tr4!sV'!trC!s`&!w^3SQ1xfPO1fOO3fRfQ!w^2TQ1@fS!u7;R!u77UQ1@fT!u7;S!u74!sV'!u7CS!u7,!t=/VQ1@fU!t=;T!t=4!sV'!t=C!s`+!vL/WQ1xfTO1fSO3fVfU!vL2XQ1@fW!tZ;V!tZ4YQ1@fX!tZEW!s`%g00NkS1y!sh,Q1wfZQ1xfWO1fVO3S1zQ1@fYQ1KO2S1{!|Z'!sr+`fXO1O2S1|!w}2Q!s`+aO2S1}!s`4b!s`'~O7S20!sc:eO2S21!sc'!#G,,!sc%22O7S23!sc:hO2S24!sc4i!sc'5O7S26!sc:kO2S27!#955!sc&8O7S29!sc:!#3}8!s`$O7S2:!s]:SO2S2;!|#6!tB&<O7S2=!sc:rO2S2>!y>6!sc&?O7S2@!s`7WO2S2A!yH@!sj&BO7S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2g00OFS2J!zU'ZQ!yP0|fWfVfMg00PVS2KQ1=Q1E!#bg$2LQ1ZO2S2M!s<$B!s4&Ng00QAS2O!t\$:!sB$:f0i201xpB0120!s9%!#bZ$QfQ1=f1f0O2O1i211y!sJ$1!sP%S2PQ2LQ1Bg00RDS2Qg00RiS2R!t&':!t\$E!t0$!t''!s1,2Rg00SHS2S!sP%f0O1O2!t%'T!uZ$BQ!sD&BO2S2UO<S2V!uv$Z!s?'!uL$WO<g00SbS2Xg00TBS2YO1Q1;Q2YO1g00TnS2ZQ1:!s3$ULS2[!s3+jS2\g00VNS2]!s;'W9S2^g00WXS2_Q2_g00X8S2`g00XXS2a!v;%YCS2b!tk,cg00YfS2dQ!s<&!th$eO4g00ZMS2fO7g00ZmQ!t6&Q2`O2S2gg00[Of0f2Q2Sg00\AS2hg00\aS2i!xo$]AQ!s8$][f0f2O2Q2iO3dg00^G!t6$>f1O3O4S2ji224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2Nf0i257__arith!s<$5O4Q2MeS2kg00^fS2l!#w?%VO2S2mO1S2n!y9$>Q1EQ!s7%oO2S2pg00_K!z$$!{=$qg00`3S2r!sQ$BO2!s\'CO2Q!s<&DO2!#zd$!s+%S2s!sK'!vq$tg00`OS2ug00`k!t%%f1O3pB0000i262Ha!yF$6S2vQ2tQ2u!sf'!t$/!sF$wQ1:Q2XQ!y02aOS2xQ1:f!}K$yQ!y0,amS2z!ws,^Q!xy$Q2`Q2\!s=9a!t1$!xk%>O2S2{Q2dg00bQS2|!s<$3O2S2}O4Q2fO7S2~g00c4S30Q2_O1!s~B!ss&cVS31!s7$}!t:'KO2O3S32!s~&O8Q2gQ2j!xt%!xh%!x_%i274__x!}u%7Q!~]&>f0O2S33!vY'@f1!#:C$34!vc07f0f]fXO2S35!yA%i287__sat10!s7$8i29!s7&1!s7$9i2:4cstr!s4$:Q2nQ2pQ2qQ2sQ2vQ!w[8Q!wL,Q!wGW!v<3A!#r#3R!#q{/36O2O3!v{%d9!sb$cQ18O3S37!wp'38Q!wkH!tJ%32g00d\S3!st%e!tX'^O2S3:O3S3;O3S3<Q2dQ!t2+!w|=!wt1@f0Q36O!$%}$S3=!s;%Q34g00e?S3!#:U$!t9$?O2S3@!{r3!x5%WO2S3A!x5%!x&%!ww%!wor~!vV,~!uXCS3B!v\$!zG&!}H$3C!u0/S3Df0f[fVO2!u0;S3E!u39!~\8e\S3F!sA$!~b$2O2S3Gf1Q!#8{%O4S3H!zKj!~_%!$,5%2S3I!z2$!xn,S3J!vJ+3J!vJCi2;4__x!#;t$;S3K!uY&!y8&f!$06&!s7&1!uQ%L!xz4!s+$;S3Mf0!$0Q+ZO2O1S3Nf[fUO3!w0=O!w05p-0p-0!t['!yI5!w4%!w&%!w9$3O2S3PO4S3Q!w/Bg00f:S3R!wK[3I!wK'I!wK+SO3S3T!wN$!#6<&S3UQ!t39g00f^S3V!#4AdP!#7W$W!tG$I!tG&g00gBS3X!sn7f5O6S3YO7!ti:Q!tdgV!td%Z!td0Q!t_:6O6S3[O7!t1QX!t1%\!t10S3]O7S3^O7O7S3_!{l,!xYW<!u42U!#6XD!|R%i2<4__x3!s4$<i2=4__p!#;p$=i2>4__p!||%>!{J3!$9|$3L!#7B$!$93$S3`!$78/0!xc$f1O2f3O2!sA3V!sA&4!}g+0!vJ$!#5Y$aO2S3b!s|%c!t<'@f!$6l+!sz$S3dQ34O2!~>7!s+$<!s+$=!s+$>f!#I]$@f[Q3NO2S3eQ1@f]Q1W!t6%f!t3$!s;'SO2O2Q!~o$]fTO6S3g!~t;!tn&1@Q1{Q3?O2fW!tv+WQ2oO2S3hQ1{O2O2eO@Q1yQ20Q2IQ!#LR/!#RB-~fWfVfIQ2k!#:4v!#BQC!{&4a!{&%i!#=NM!#B:1!x?$j!wo1Q!#B2&!vq6!umj!#@SQiQ!#@5$k!#@5S!#?{+j!xq$S3l!#9o3Q!#?c=3EQ!#9RW!#98BQ!#3cbk!#3c0!sSA!#9M$!y=+!#45I!#4,$!#3}$!#3u8!~b,l!~b'3dQ3j!~YKQ!}sH}!}s03hQ1}!}i/3Q2H!}i0!#\H-22!}i$E!}i~!}iQe!}i%m!}i]eO2S3n!}i~!}ihmQ!#K92f!up%oO3S3p!~#^nQ!#Jw%fO2S3qO2S3r!~2~!~2~!~23p!~2Um!~2~r!~2/n!~2p21Q3q!~2021!~2/6Q2G!~21!#fo,25!~2$A!~2~!~2Qh!{@%s!~2]hO2S3t!~2~!~2hsQ!}t%u!}t^t!xg$S3v!}i~!}i~!}i3u!}iUs!}i~v!}i/t!}iq4!}i44!}i/9Q2F!}i1!#pu,28!}i$=!}i~!}iQk!}i%w!}i]kO2S3x!}i~!}ihw!#<u3lO2S3yO3O3S3z!~#^x!#<u&!sw${O2S3|!~2~!~2~!~23z!~2Uw!~2~|!~2/x!~2q7Q3{!~217!~2/:Q2E!t^$LQ33Q2rf0!x]$O2g00gf!~I'\Q1@!#Tn$1nO2!y,%f1!#Tk$}!~_$!#{q&ZO1f1O3fYfXf;!#wr$Q!#r3'XO2S3~O1S40!|w'EQ!s7%1O2S42!|K1LQ1?Q2rf4!z@%4!}T,Q1@f_!tZ/5!tZ$44O2f!#fO&6O2S45Q2rf7!sf&6!w?%g00i5S47Q2Yg00iUS48g00jAS49!sD%jjS4!sO&k!#xE+4;g00l<S4<!s9$]O2S4=O3Q!s\$Q!s<&!#|p$O2S4>!s9'\O2S4?O3O3g00leS4@O2!{Y'O3S4A!{^,!#f|`!#5]%!#^#'4B!#3N+!#6_l!#6e2nO2O3!#41+3IO3O3S4C!#3x'!|=I!{z'CQ3C!xU02!xU/3!xU%!#wo1!|5/f0f9fcf2f^O4!|+%i2?2H!#~D$?i2@1H!s1$@!zZ%n20010!s#$12!s/&!|]6!$${%@Q3}Q2LO2S4E!#ox$4F!s?,1BO2S4G!#j$$!$%%2!tC$!{\$2PQ4EQ4Gg00mQ!sK'!s%/@!$$P9!s1/@!sS&2S!zf%n!#qh$!s1$ZQ1!uT&O4O2i2A1m!s]$Ai2B1n!s1$BQ3}!uB$!{E$3}O2!$&9$Q2VOBS4HQ1DQ1D!$%'&DO2O<Q40Q!}W8!}M&@Q44!uy&I!sY$f3Q45Q!}''Q!{Nm3Ig00o>Q3y!{P+J!{PC!#<BP4CQ2cO3S4K!#<+1!{2P2rf1!#4$%!#eT&1!#vK+!vS'D!$$<%!{:E1f]!{:'!{4%!{/81!{/?O4Q4Fe!x9C>f]!x,-3BQ3Df0faf\O2!tMD!|VA!yZCf]!#rv+\!$|I%4M!ye13KQ!#sG0`O2O1S4Nfaf[!#sG+!tpZ2K!#<&%4EfYO2S4O!th&YQ41O2!|:$S4PO2S4Q!sP'G!sP%RQ4PO2g00oeQ4OQ4PQ!s9$!~iFQ4HfYfY!|~%fYO2O<g010M!sj$PQ2Sp-0!t'$O3O6!vc@!t_%If]!yw%4MQ44O2!v\,!#md3:Q!#;O%11!#:i'=Q4>O3S4SQ48!s:'?!#;$,tO1O2O3Q4@O2O2!sg%!sQ-!s|%;!sW't!sR%S!sW&S4T!sX'T!saCs!sa%!td+?O3!sl&!#</+!s$%!#xA2!#|U,4O2f2!#|R+f1Q3PO4!#40B!#3YD!#<MD!#y4]S!#y4&4O2O3S4UQ2!#y+,!#w>o!#xf$S!t%+[!t-rZ!t-2!#x087O6!#HWC\!sp0!s$%!#I~_!#8-%S!#I~G!wJ%!#@g+7O8!#8_J!s+$<i2C4__x!s@%C!s+$!#J891:Q!#9%%>!#J8$!%3@&4f5O2!#AL%!%2U&!#x&+2!#xE$4!%/s&!sA1V!sA&7!#9r&f2!#xE$4O!$\e'!#kW'@Q1@f3!#BY-!sL$S4VQ1BO2!tU%!sk$5!t:$4V!#K|/!#:e7!#L0,C!#L6-!#xl'aQ4NO2S4WQ1@fc!#xl%Q1=Q!s8+!#xi$4Nfa!#;X%2fZO9!#;ZdQeO=i2D2Hj!sf$Di2E1!s1%EQ2:eQ1yQ2=Q2D!#XL0!$I#,2<fWfVf5!#DX%2L!#AA%X!uQ$B!s4&Y!#8Z@!#Ba&!sW%Q2UO<!#V=4!#4v$!#4m+!#I-?cQ2dQ2c!{F+!zi9Q4Yf!v7%5O4Q4Xe!#Z_~!#Z_LS!#5Q$Z!#Z_\SO2S4[!#Z_~!#Z_e4Z!#MT&c!up'pO2!#M\$\!#Z\\4[!}o$B!st$S4]O2S4^!#Z\~!#Z\M!#9T9U!#9nQ3Y!#ZXF!yW+S4_O7S4`Q!$1s%4a!#93`!$2v0Q4_!#[al1GQ!$1I&!#Wv$!$1f'!%Aw%S4bQ!$0t%4!#\5&4^!#\5,4[O!$0kL!$0O$!#HM$PO2f[O2S4d!$0Q-4e!y=<!#\Y+;Q4]!#\Y0;O!#\Y,@Q2C!#6?0!$W[,2?fWfVf1Q!$Un+tO1S4f!#Ys%g!s<$Z!s4&h!#G{AfQ1ZQ2QQ!$U3KT!tU$ZQ2WO<!$T`&W!#6}ceQ2dQ2e!#6}Ch!#6}-g!#6}~!#6}Mr!#6}$!$3@]rO2S4!$3@~!$3@f4!$3@%4!$3@]4!$3@%4!$3@~!$3@M!#50b!$3@T4!$3@t!#5-+!$3@-4!$3@L!#4bG>!$3@22>!#4b&!#4Y/!$dT72BfWfVf0!#4c,!#g#%1S4m!sX'O2S4!$\s$!sh'!s>,o!#4wA!sk+!#4|R!ts'!sd'!#`X$!tG,pO<!t^3Q!s;$!#5H`b!t52q!y3$q!#5XCo!#5X-n!#5X~!#5XMW!#5X$r!#5X\WO2S4s!#5X~!#5Xfr!#EW%4qQ3:!#EO$t!#5c]sQ3>!yr,^O2S4uO2S4v!#ET~!#ET}4`!#EnR[!#61G!yn'S4wO7Q3]!#Wwft!#Ej1w!#Eju4b!#Ep%4Q!#Ep-!%_:&3a!#VL/4!$-/-4sO!$OYR]!#W`$[O2Q!#Ei/!yO<!#8&+AQ4u!#8&0A!#8&%O4!s$1!$}3-zfYfXO4ei2F2A9!v&$Fi2G2A8!s2$G!#VZ&11!#gu4012@i2H2A!vt%H!#W-'!sR<I2A6!s2$I!sREJ2A!#X4$J!sREK2A!xN%K!sREL2A!$VG$L!sREM2A!$VW$M!sREN2A!$W9$N!sR=!%%M0:Q1xf7O1f6O3f9f8!wM$O2Hd!sm$Oi2P3Hb!sz%Pi2Q3Hb!t;%Qi2R3HS!s@%Ri2S3HS!s@%S!t['T2bs!s2$Ti2U1b!s1$Ui2V1!s<%Vi2W1!sS%W!s+$Ao").
Qed.

Lemma set_tree_fc_twice : forall s t a b, set_tree_fc (set_tree_fc s t a) t b = set_tree_fc s t b.
Proof. intros s [| |] a b; reflexivity. Qed.
Lemma tree_fc_set_tree_fc : forall s t a, tree_fc (set_tree_fc s t a) t = a.
Proof. intros s [| |] a; reflexivity. Qed.
(* [comment removed for export] *)
Lemma tree_dl_set_tree_dl : forall s t a, tree_dl (set_tree_dl s t a) t = a.
Proof. intros s [| |] a; reflexivity. Qed.

Section Rel2.
Variables (F : franges) (mem0 : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation BR := (BR F mem0 S p PBL).
Hypothesis HL : BRH F S p PBL.
(* [comment removed for export] *)
Hypothesis HFS : sub_franges F S dsl_SIZE.

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

(* [comment removed for export] *)
Local Ltac scalar_tail UPD :=
  intros m s v (A & B & C & D & E & G & H & I & J);
  destruct HL as (HS & HPB & Hdisj & _); unfold BR, dsl_SIZE in *;
  split; [apply UPD; unfold dsl_SIZE; try lia; exact A|];
  split; [apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply HFS; cbn in Hx; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_opt_len : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 5912)) (Z_to_le_bytes 8 v)) (set_opt_len s v).
Proof. scalar_tail dsl_upd_opt_len. Qed.
Lemma BR_st_static_len : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 5920)) (Z_to_le_bytes 8 v)) (set_static_len s v).
Proof. scalar_tail dsl_upd_static_len. Qed.
Lemma BR_st_matches : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 v)) (set_matches s v).
Proof. scalar_tail dsl_upd_matches. Qed.
Lemma BR_st_sym_next : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 5900)) (Z_to_le_bytes 4 v)) (set_sym_next s v).
Proof. scalar_tail dsl_upd_sym_next. Qed.
Lemma BR_st_heap_len : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 5300)) (Z_to_le_bytes 4 v)) (set_heap_len s v).
Proof. scalar_tail dsl_upd_heap_len. Qed.
Lemma BR_st_heap_max : forall m s v,
  BR m s -> BR (wbytes m (zw (S + 5304)) (Z_to_le_bytes 4 v)) (set_heap_max s v).
Proof. scalar_tail dsl_upd_heap_max. Qed.
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma BR_st_fc : forall m s t i v,
  BR m s -> 0 <= i < tsize t ->
  BR (wbytes m (zw (S + toff t + 4 * i)) (Z_to_le_bytes 2 v)) (set_tree_fc s t (arr_set (tree_fc s t) i (wrap16 v))).
Proof.
  intros m s t i v (A & B & C & D & E & G & H & I & J) Hi.
  destruct HL as (HS & HPB & Hdisj & _). unfold BR, dsl_SIZE in *. pose proof (toff_tsize t) as Ht.
  split.
  { apply (proj2 (scalars_set_tree_fc _ _ _ _ _ _ _ _ _ _)).
    replace (S + toff t + 4 * i) with (S + toff t + 4 * i + 0) by lia.
    apply scalars_tree_set; unfold dsl_SIZE; try lia. exact A. }
  split; [apply arrays_set_fc; unfold dsl_SIZE; try lia; assumption|].
  split; [apply tree_lens_set_fc; [exact C | rewrite arr_len_set; apply tree_lens_fc; exact C]|].
  split; [replace (ds_pending_buf (set_tree_fc s t _)) with (ds_pending_buf s) by (destruct t; reflexivity); other9 D|].
  split; [replace (ds_pending_buf (set_tree_fc s t _)) with (ds_pending_buf s) by (destruct t; reflexivity); exact E|].
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply HFS; cbn in Hx; lia]|].
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

Lemma BR_st_dl : forall m s t i v,
  BR m s -> 0 <= i < tsize t ->
  BR (wbytes m (zw (S + toff t + 4 * i + 2)) (Z_to_le_bytes 2 v)) (set_tree_dl s t (arr_set (tree_dl s t) i (wrap16 v))).
Proof.
  intros m s t i v (A & B & C & D & E & G & H & I & J) Hi.
  destruct HL as (HS & HPB & Hdisj & _). unfold BR, dsl_SIZE in *. pose proof (toff_tsize t) as Ht.
  split.
  { apply (proj2 (scalars_set_tree_dl _ _ _ _ _ _ _ _ _ _)).
    apply scalars_tree_set; unfold dsl_SIZE; try lia. exact A. }
  split; [apply arrays_set_dl; unfold dsl_SIZE; try lia; assumption|].
  split; [apply tree_lens_set_dl; [exact C | rewrite arr_len_set; apply tree_lens_dl; exact C]|].
  split; [replace (ds_pending_buf (set_tree_dl s t _)) with (ds_pending_buf s) by (destruct t; reflexivity); other9 D|].
  split; [replace (ds_pending_buf (set_tree_dl s t _)) with (ds_pending_buf s) by (destruct t; reflexivity); exact E|].
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply HFS; cbn in Hx; lia]|].
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx. apply wbytes_grows. exact (J x Hx).
Qed.

(* [comment removed for export] *)
Local Ltac arr_tail AUPD SUPD :=
  intros m s i v (A & B & C & D & E & G & H & I & J) Hi;
  destruct HL as (HS & HPB & Hdisj & _); unfold BR, dsl_SIZE in *;
  split; [apply SUPD; unfold dsl_SIZE; try lia; exact A|];
  split; [apply AUPD; unfold dsl_SIZE; try lia; assumption|];
  split; [unfold tree_lens, heap_set, depth_set, bl_count_set in *; dsred; rewrite ?arr_len_set; exact C|];
  split; [unfold heap_set, depth_set, bl_count_set; dsred; other9 D|];
  split; [unfold heap_set, depth_set, bl_count_set; dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply HFS; cbn in Hx; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_heap : forall m s i v,
  BR m s -> 0 <= i < 573 ->
  BR (wbytes m (zw (S + 3008 + 4 * i)) (Z_to_le_bytes 4 v)) (heap_set s i v).
Proof. arr_tail arrays_heap_set scalars_heap_set. Qed.
Lemma BR_st_depth : forall m s i v,
  BR m s -> 0 <= i < 573 ->
  BR (wbytes m (zw (S + 5308 + i)) (Z_to_le_bytes 1 v)) (depth_set s i v).
Proof. arr_tail arrays_depth_set scalars_depth_set. Qed.
Lemma BR_st_bl_count : forall m s i v,
  BR m s -> 0 <= i < 16 ->
  BR (wbytes m (zw (S + 2976 + 2 * i)) (Z_to_le_bytes 2 v)) (bl_count_set s i v).
Proof. arr_tail arrays_bl_count_set scalars_bl_count_set. Qed.

End Rel2.

(* [comment removed for export] *)
Lemma frame_fix : forall (R regs : bvmap 5 word) (a : reg) (L : list reg),
  getr R a = getr regs a ->
  (forall r : reg, reg_in r (a :: L) = false -> getr R r = getr regs r) ->
  forall r : reg, reg_in r L = false -> getr R r = getr regs r.
Proof.
  intros R regs a L Ha HL r Hr. destruct (bv_eqb r a) eqn:E.
  - assert (r = a) by (apply bv_eq; unfold bv_eqb in E; lia). subst r. exact Ha.
  - apply HL. cbn [reg_in]. rewrite E, Hr. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma franges_apart : forall F a n b k,
  sub_franges F a n -> disj_franges F b k -> 0 < n -> 0 < k -> a + n <= b \/ b + k <= a.
Proof.
  intros F a n b k Hs Hd Hn Hk.
  destruct (Z_le_gt_dec (a + n) b) as [|H1]; [left; lia|].
  destruct (Z_le_gt_dec (b + k) a) as [|H2]; [right; lia|].
  exfalso. destruct (Z_le_gt_dec a b).
  - apply (Hd b ltac:(lia)). apply Hs. lia.
  - apply (Hd a ltac:(lia)). apply Hs. lia.
Qed.

Lemma sub_franges_mono : forall F a n b k,
  sub_franges F a n -> a <= b -> b + k <= a + n -> sub_franges F b k.
Proof. intros F a n b k H H1 H2 x Hx. apply H. lia. Qed.


End WithImage.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac br_fwd HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwd HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma upd4_congr : forall s A A' P P' B B' V V',
  A = A' -> P = P' -> B = B' -> V = V' -> upd4 s A P B V = upd4 s A' P' B' V'.
Proof. intros; subst; reflexivity. Qed.

End FXG.
Ltac u4 t :=
  lazymatch t with
  | set_bi_valid ?t1 ?v =>
      let r := u4 t1 in lazymatch r with upd4 ?s ?A ?P ?B ?V => constr:(upd4 s A P B v) end
  | set_bi_buf ?t1 ?v =>
      let r := u4 t1 in lazymatch r with upd4 ?s ?A ?P ?B ?V => constr:(upd4 s A P v V) end
  | set_pending ?t1 ?v =>
      let r := u4 t1 in lazymatch r with upd4 ?s ?A ?P ?B ?V => constr:(upd4 s A v B V) end
  | set_pending_buf ?t1 ?v =>
      let r := u4 t1 in lazymatch r with upd4 ?s ?A ?P ?B ?V => constr:(upd4 s v P B V) end
  | upd4 _ _ _ _ _ => t
  | ?s => constr:(upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s))
  end.
Ltac st_eq :=
  lazymatch goal with
  | |- ?a = ?b =>
      let a' := u4 a in let b' := u4 b in
      change (a' = b'); apply upd4_congr; dsred
  end.
