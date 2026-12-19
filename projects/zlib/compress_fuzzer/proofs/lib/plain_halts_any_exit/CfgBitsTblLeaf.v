(* K-PARAMETRIC RE-CUT (BITSROW8-BUILD; TL ; q7 SHAPE ; a5-2 12670) of CfgBitsTblLeaf.v base md5 — owner an earlier development run (the dest's line 1) — under an earlier development run consent 12677/12851; cut 2026-09-05 by an earlier development run fork an earlier development run: every bound-bearing lemma cut ONCE at KB (Section, Variable KB, Hypothesis HK : 8 <= KB /\ KB <= 39), the landed names re-stated VERBATIM as the 14-instances (no carrier renamed); the 8-instances live in CfgBits8Inst.v. *)
(** * CfgBitsTblLeaf — the BITS8 TABLE THEORY as a header-light LEAF (by date -u; bits8-v1 r4).
    an earlier development run STOP #4 / an earlier development run's cure (A) (their prep CfgBitsTblLeaf.v 29291912, a build machine rc 0): the table-interface Definitions of record
    (SubPD, TblPD, FETCH_LT8_STMT, FIX_TBLPD_STMT — moved VERBATIM from CfgBits8Defs.v ) and the whole theory of CfgBitsTbl.v 
    (moved VERBATIM) under a MINIMAL Require header (Inftrees, ZBitsIn, Inflate, InflateThy, the ROOT ItGTbl* copies), so the ReachMode home
    (StepReach / StepPres: a5 665m (2) rm_tblpd, 665p rm_tblpdCL) can Require it without a cycle.  STATEMENT-IDENTICAL split: no Definition or
    Theorem text changes; CfgBitsTbl.v becomes a re-export shim and CfgBits8Defs.v Requires (Export) this leaf.
    NOTE (q4 side finding): two ItGTbl* copies exist (tree root vs Spec/PngModel); TblPD's RootPrefixDet is the ROOT copy's — never equate by name.
    Original CfgBitsTbl.v header (fork T1's provenance) follows verbatim: *)
(** * CfgBitsTbl — the TABLE side of the BITS8 discharge (an earlier development run fork T1, 2026-09-02).
    Consumes the interface leaf CfgBits8Defs (TblPD / SubPD and the *_STMT shapes) and proves:
      fetch_lt8      : FETCH_LT8_STMT                         (closed, exactly the STMT)
      fetch2_lt8_gen : the level-2 fetch bound + two premises          (0 <= c_op lst; the op = 0 fixed entry has 0 <= c_bits)
      fetch2_lt8_ptr : the level-2 fetch bound + premise 0 < c_op lst  (the pointer case, the only one the run reaches)
      decode_lt8_gen / decode_lt8_ptr : the two-level decode bound + a premise on [sub] (SubGuardGen / SubGuardPtr)
      fix_tblpd      : FIX_TBLPD_STMT                          (closed; decidable checker + vm_compute)
      it_tblpd_root  : the root half of the it_model table facts           (closed)
      it_subpd_wf    : the SUB half (SubPD) under the it_wf type/codes premise ITWF  (closed, NEW theory, sections S1-S8)
      it_tblpd_wf    : TblPD of an it_model output + the it_wf type/codes premise ITWF          (closed)
    INTERFACE NOTE: the level-2 fetch / decode / it_model facts carry the premises named above (op sign, the pointer guard,
    the it_wf type/codes bound); the development run's first drafts without them were refuted at concrete tables (kept in the fork's ride dir, not here).

    The sub half (S1-S8) mirrors ItGTblReplLoop's root argument on the sub phase of it_step: in phase 2 the
    current sub-table [next, next + 2^curr) is a root-shaped table of width curr whose position, scaled by 2^root,
    runs the same ClassDone/CovBelow clauses (classdone_fill_short / cov_step_short reused verbatim on the shifted
    VIEW); a pointer's unit completes exactly when the sub position reaches 2^15, which is repl_at_full; the
    sizing clause [ustart + 2^(15-root) - P <= pmass (curr+root) count] is what it_subsz's "left" loop establishes
    (subsz_spec) and what every later trip preserves, and it is what forces len - root <= curr (the fill really
    writes).  Completed sub-tables live below next and are never touched again (DonePtrs/PtrOk).

    Argument for the fetch loops (root and sub-table alike): the loop pulls a byte while the entry selected by the
    current low bits is wider than [bits]; a pull appends the byte ABOVE the [bits] valid bits, so the index selected
    after the pull agrees with the one before it modulo 2^bits (Z.land x (2^n-1) = x mod 2^n for EVERY x, so no
    sign premise on hold is needed); RootPrefixDet at k := bits then says the new entry cannot be <= bits wide
    without the old one being equally wide — contradicting the pull.  So after the LAST pull the entry is wider than
    bits - 8, i.e. bits < c_bits h + 8.  Invariant: [bits < 8 \/ bits - 8 < c_bits (entry at bits)]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base ZBitsIn Inftrees InflateFast Inflate InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ItGTblRev ItGTblGeom ItGTblSortWin ItGTblCover ItGTblReplInv ItGTblReplLoop ItGTblRepl.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_CfgBitsTblLeaf () := KReplay.lz_vm "#$y6I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00C!t-q4Base4zarr!u/{4ItSt00C8!t,b;ItGTblCover8CovCtxOk!s|p6CovInvC56Stdlib6ZArith6BinInt1Z2ltC!vCz6x_roo!t,|5s_lenI47Corelib4Init5Logic3and00!uj>eK!s]+7Numbers7BinNums1Z02!sD=8positive03!sKG1!tm82eq00I!tP?0!wZ~mask!v9<3sub!sC=pow!ulG2!xa|x_maxC!xa8not!xC@1!tc{7x_codes!wy~lens!~td=!~t%SortWin6sw_cn!~Z~_work!u'r7sw!s}i:!s}%Geom7it_massK!yl19Datatypes3nat!~q/!sE7!~F:or!#8rq3Pos!}U=add!t<d>CfgBitsTblLeaf6ustar!#7j~low!uH=mul!uHd9!v^%Rev4zre!#;P<6to_nat!t[=div!|=|s_huff!|=voffs!x+~sym!#6V{s_countI!}0;4bool!#=}=3lt!#:j=eqb!#CEsBelow!w4~tbl!z@~drop!t,~curr!t,~nex!}r=6modulo!#K-v6c_bits!#?{79False_ind!th<>pow_pos_nonneg!#9>74True!{O>:pow!sf&!#:E;4list01I4!sj&9micromega:ZM!s1';!t#%!v8$!#Ex-!sr80K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op205K!uOA1!sF<6option!t7K3!uxF3!wK<8B!sJ&C!zx@CZ!sT$Checker_soundK!#N::!uQ=!#9I$1!t:A=!t:0C!zj<4f!yU5!tS%5!~v$!#DJq:pow2_pos_z!w8F5!y_E!z&F4!w&83and01!#4];7div_p!#FG=Bdiv_lt_upper_bound!#6]76eq_ind!zEI!uDF3!t`<9pow_add_r!tW88!tW%_r!#HMr9pos_split!#G,m;zrev!#8~%!s}n7!s}$l!#<s=of_nat!{[q!#I'$_pow!}?6;ZifyClasses7rew_iff!#K3=ax!sjB5mkrel!xq9iff_refl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#:`;3nat!#;F7!t6+@!wy%_!w+&eq!v\<8max_spec!|/<transC5!sD'!#Z9&6IntDef!#\L$!sE?add!sE?sub!tI87f_equal!#APA!#:k6!#AP:!#;?D5Psatz06!sOK5!sOK!tIL4!#5E=3Pol!#;K-!#^l53!v,N!#@qF!#6|E7!t_>N!uo8!sg2!vcL7!#7MsCtxLeaf!#l&e!t$25SubSt!#o,z6ItStep!#h=|7it_stepK!u7~tep01!#9Ko=cov!u,$_cont!xAs;cont_fields!t&s:ContF!t%%!w9z;it_rev_incr!#SVv4zset!t#ytbl!w7s4FILL!#W|}use!#V:<4la!#K#92e!#|Dzt!wdz7mkCodeT!#Dl<shift!#^>{8it_subsz!y8s<after_fill_aI!wYwCod!#PZf!u->b!t's8DonePtrs!u+~_c!t'd!#jm%ReplInv8UnitDone!u's6LeafOp!v&~_!#rwe!v&,Loop9Class!v+w4view!v&~_!u$tAsub_completed_pt!#U^s5Ptr!#E3t?sub_len_le!#kd$!t-r=sub_pos_facts!#:,wc_!#nrs!t#$5c_va!#>ls5pmass!}AsEstep!w-$advance!#F5$!#<7:;le_gt_cases!#NxE6!#d[A2!#nU<ltb_irrefl!#V5<eqb_!sHEspec!#Wm;7reflect!#p0=8lt!skB8BoolSpec!#mvG!#PPd!#^v+=land_ones_mo!#Cs<=mod!xS$b!#iR<or!#Lxe:!yt,=RootPrefixDe!yh==pow_le_mono!#d2f!{E1Bpos_in_root_unit_z!ut<2!}hs9!}h$_d!#]n96eq_sym!#ia<eqb_neq!tes7Subsz!#8`t:subsz!#`V$!uJ<sub_0!#ibt=!w1%zero_on!t+d!#U#-7!#JZ$!#nQ<6eq_d!~|46Specif7sum!$,AA;le_antisym!x{=4suc!vu=9lt_succ!vwf!$:<,?mul_lt_cancel_r!#7S<mul!tN%l!tNo8z!#V&$j!#w39x!$;A3!#9V,prod00!#}a';setoid_ring<Ring_polynom!#a6%!#i@+!sP/:!u_%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK5!sPL7!sPL!#vg8!$+G$!u?9!sl0>mk_monpol_lis!$:B=opp!~W=quotrem!wWE3Mon!x#G3P!|d$!sNFeq!sLE:norm!wx%!vvL!#xA<<mul!|EE!|n$add_distr!sO>D!}?$!#;j%!#vz$_!#^~w5u8_idK!#Vg{1!u'w2u8!s}w3u16!$7Zwu16_i!$GSs9ptrok_ex!#_Hw:tset_oth!#4y,!#p7A1!#sKB2!sGC3!#D<r>classdone_zero!#?kscovbelow!t+$!#3MK6!#63<mul_1_!#PYs8!#Ad$15!t#s@!#Be,above!uQ<Amul!#4y&!$+|%!u|@0_!#OL=sub_diag!{`w9!{`$same!#t6~tep!#KFf!{U1@step_shape_break!#wP~fil!wh=!#kF$r!tN~_her!#`&s5SubPD!u+{9!vT$nish!xgs?!xg$!xa$_cond!#J3o!$]I%!#N&w;!#\w,!t#d!#Xt+@!#Jg$!#yr,!#9p4!$4i-;!$7U%_rev!#uy2Peano2le!$4j7!sk/9and_morph!{}34Znat5Nat2Z6inj_le!$7^Beq!$946!sn%Z2Nat2id!sjB8or!t\9!#Ee0!#6I$!#Ee$!wGc!#oh0Aunit_done_at_ful!#:usDrootprefixdet_ext_on".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Open Scope Z_scope.

(* ===== the table-interface Definitions, from CfgBits8Defs.v (verbatim) ===== *)
(** ** The table interface (T1 proves; T3/T4 consume as Section Hypotheses of EXACTLY these types).
    TblPD t root = the canonical-table facts the fetch loops need: root-level prefix-determinism (ItGTblRepl.RootPrefixDet),
    positive root widths within root, and the SUB-TABLE half: every level-2 pointer entry (op & 0xf0 = 0, op <> 0 — the
    shape inf_decode's sub_len/sub_dist dispatch on) owns a sub-table at [c_val, c_val + 2^op) that is itself
    prefix-deterministic within its width with positive widths.  (An op = 0 "pointer" — sub_dist's degenerate case — has a
    one-entry sub-table and needs no property: the fetch2 loop's entry is then fixed.) *)
Definition SubPD (t : ztbl) (root : Z) : Prop :=
  forall i, 0 <= i < 2 ^ root -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
    RootPrefixDet (fun j => t (c_val (t i) + j)) (c_op (t i))
    /\ (forall j, 0 <= j < 2 ^ (c_op (t i)) -> 1 <= c_bits (t (c_val (t i) + j))).

Definition TblPD (t : ztbl) (root : Z) : Prop :=
  0 <= root
  /\ RootPrefixDet t root
  /\ (forall i, 0 <= i < 2 ^ root -> 1 <= c_bits (t i) <= root)
  /\ SubPD t root.

(** the root fetch leaves [c_bits h <= bits' < c_bits h + 8] from bits < 8 (so DROPBITS (c_bits h) leaves < 8) *)
Definition FETCH_LT_STMT_K (KB : Z) : Prop :=
  forall t rb b h b', TblPD t rb -> br_bits b < KB -> 0 <= br_hold b ->
    inf_fetch t rb b = FetchOk h b' -> c_bits h <= br_bits b' /\ br_bits b' < Z.max KB (c_bits h + 8).
(* BITSROW8-BUILD: the landed STMT, convertible to FETCH_LT_STMT_K 14 *)
Definition FETCH_LT8_STMT : Prop :=
  forall t rb b h b', TblPD t rb -> br_bits b < 14 -> 0 <= br_hold b ->
    inf_fetch t rb b = FetchOk h b' -> c_bits h <= br_bits b' /\ br_bits b' < Z.max 14 (c_bits h + 8).

(** TblPD at the tables the run decodes with (T1 proves; T3/T4 consume):
    - it_model outputs: root half = ItGTblReplLoop.it_prefixdet_root + ItGTblCover.it_covers_root_pos; sub half = NEW theory
      (the sub phase of it_step mirrors the root replication argument);
    - the fixed tables lenfix (root 9) / distfix (root 5): finite, decidable. *)
Definition FIX_TBLPD_STMT : Prop := TblPD lenfix 9 /\ TblPD distfix 5.


(* ===== the theory, from CfgBitsTbl.v (verbatim) ===== *)

(* ######################################################################### *)
(* 1.  Arithmetic: BITS(n) is a residue, pulls preserve residues               *)
(* ######################################################################### *)

Lemma cbt_bits_of_mod : forall n b, 0 <= n -> br_bits_of n b = br_hold b mod 2 ^ n.
Proof.
  intros n b Hn. unfold br_bits_of. rewrite Z.shiftl_1_l. apply land_ones_mod. exact Hn.
Qed.

Lemma cbt_pullbyte_fields : forall b b', br_pullbyte b = Some b' ->
  br_bits b' = br_bits b + 8
  /\ br_hold b' = br_hold b + Z.shiftl (br_in b (br_next b)) (br_bits b).
Proof.
  intros b b' H. unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  injection H as <-. cbn [br_bits br_hold]. split; reflexivity.
Qed.

(** (x mod 2^a) mod 2^k = x mod 2^(min a k) *)
Lemma cbt_mod2_mod2 : forall x a k, 0 <= a -> 0 <= k ->
  (x mod 2 ^ a) mod 2 ^ k = x mod 2 ^ (Z.min a k).
Proof.
  intros x a k Ha Hk.
  destruct (Z.le_ge_cases k a) as [Hle|Hge].
  - rewrite Z.min_r by lia. apply mod_pow2_tower. lia.
  - rewrite Z.min_l by lia. apply Z.mod_small.
    pose proof (Z.mod_pos_bound x (2 ^ a) (pow2_pos_z a Ha)).
    pose proof (Z.pow_le_mono_r 2 a k ltac:(lia) ltac:(lia)). lia.
Qed.

(** adding a multiple of 2^k does not change residues mod 2^m for m <= k *)
Lemma cbt_mod_add_pow2 : forall x y k m, 0 <= m <= k ->
  (x + y * 2 ^ k) mod 2 ^ m = x mod 2 ^ m.
Proof.
  intros x y k m Hm.
  replace (y * 2 ^ k) with ((y * 2 ^ (k - m)) * 2 ^ m).
  - apply Z_mod_plus_full.
  - rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia. f_equal. f_equal. lia.
Qed.

(** dividing out the low cb bits of a pull: the byte lands k = bits - cb above the sub-index *)
Lemma cbt_div_shift : forall x y cb k, 0 <= cb -> 0 <= k ->
  (x + y * 2 ^ (cb + k)) / 2 ^ cb = x / 2 ^ cb + y * 2 ^ k.
Proof.
  intros x y cb k Hcb Hk.
  rewrite Z.pow_add_r by lia.
  replace (y * (2 ^ cb * 2 ^ k)) with ((y * 2 ^ k) * 2 ^ cb) by ring.
  pose proof (pow2_pos_z cb Hcb).
  apply Z.div_add. lia.
Qed.

(* ######################################################################### *)
(* 2.  The root fetch loop                                                    *)
(* ######################################################################### *)

(* bits14 v3 (an earlier development run F7B finding, row 7788 3(c')): the tree's ORIGINAL precise fetch-loop section, VERBATIM ( :130-:188) — FInv /
   finv_pull / fetch_go_lt8 keep their names and the PRECISE pulled-branch bound `br_bits b' < c_bits h + 8`, which W8's StepReach
   (cand11 fetch_root_le :2524) consumes.  The bits14 family's `< 14` world uses the widened twins in Section FetchLoop14 below. *)
Section FetchLoop.
  Variable t : ztbl.
  Variable rb : Z.
  Hypothesis Hpd : TblPD t rb.

  Lemma cbt_idx_range : forall b, 0 <= br_bits_of rb b < 2 ^ rb.
  Proof.
    intros b. pose proof Hpd as (Hrb & _).
    rewrite (cbt_bits_of_mod rb b Hrb). apply Z.mod_pos_bound, pow2_pos_z. exact Hrb.
  Qed.

  (** the loop invariant: either nothing was pulled yet, or the entry now selected is wider than bits - 8 *)
  Definition FInv (b : BR) : Prop :=
    br_bits b < 8 \/ br_bits b - 8 < c_bits (t (br_bits_of rb b)).

  Lemma finv_pull : forall b b',
    br_bits b < c_bits (t (br_bits_of rb b)) -> br_pullbyte b = Some b' -> FInv b'.
  Proof.
    intros b b' Hlt Hp.
    destruct (cbt_pullbyte_fields b b' Hp) as [Hbits Hhold].
    destruct (Z.lt_ge_cases (br_bits b) 0) as [Hneg|Hnn].
    - left. lia.
    - right. rewrite Hbits.
      destruct (Z.lt_ge_cases (br_bits b) (c_bits (t (br_bits_of rb b')))) as [Hok|Hbad]; [lia|exfalso].
      pose proof Hpd as (Hrb & Hpd1 & _ & _).
      pose proof (cbt_idx_range b') as Hi'.
      pose proof (cbt_idx_range b) as Hi.
      assert (Hagree : br_bits_of rb b' mod 2 ^ br_bits b = br_bits_of rb b mod 2 ^ br_bits b).
      { rewrite (cbt_bits_of_mod rb b' Hrb), (cbt_bits_of_mod rb b Hrb).
        rewrite (cbt_mod2_mod2 (br_hold b') rb (br_bits b) Hrb Hnn).
        rewrite (cbt_mod2_mod2 (br_hold b) rb (br_bits b) Hrb Hnn).
        rewrite Hhold, Z.shiftl_mul_pow2 by exact Hnn.
        apply cbt_mod_add_pow2. lia. }
      pose proof (Hpd1 _ _ (br_bits b) Hi' Hi Hnn Hbad Hagree) as Heq.
      lia.
  Qed.

  Lemma fetch_go_lt8 : forall f b h b',
    FInv b -> inf_fetch_go f t rb b = FetchOk h b' ->
    (exists i, 0 <= i < 2 ^ rb /\ t i = h)
    /\ c_bits h <= br_bits b' /\ br_bits b' < c_bits h + 8.
  Proof.
    induction f as [|f IH]; intros b h b' Hinv Hgo;
      cbn [inf_fetch_go] in Hgo; [discriminate|].
    cbv zeta in Hgo. revert Hgo.
    match goal with
    | |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Hle
    end; intros Hgo.
    - apply Z.leb_le in Hle. injection Hgo as Hh Hb. subst h b'.
      pose proof Hpd as (Hrb & _ & Hw & _).
      pose proof (cbt_idx_range b) as Hi.
      pose proof (Hw _ Hi).
      split; [exists (br_bits_of rb b); split; [exact Hi | reflexivity] |].
      destruct Hinv; split; lia.
    - apply Z.leb_gt in Hle. revert Hgo.
      destruct (br_pullbyte b) as [b1|] eqn:Hp; intros Hgo; [|discriminate].
      exact (IH b1 h b' (finv_pull b b1 Hle Hp) Hgo).
  Qed.
End FetchLoop.

Section FetchLoop14.
  Variable t : ztbl.
  Variable rb : Z.
  Hypothesis Hpd : TblPD t rb.

  Lemma cbt_idx_range14 : forall b, 0 <= br_bits_of rb b < 2 ^ rb.
  Proof.
    intros b. pose proof Hpd as (Hrb & _).
    rewrite (cbt_bits_of_mod rb b Hrb). apply Z.mod_pos_bound, pow2_pos_z. exact Hrb.
  Qed.

  (** the loop invariant: either nothing was pulled yet, or the entry now selected is wider than bits - 8 *)
  Definition FInv14 (b : BR) : Prop :=
    br_bits b < 14 \/ br_bits b - 8 < c_bits (t (br_bits_of rb b)).  (* F7B: the entry bound is < 14 *)

  Lemma finv14_pull : forall b b',
    br_bits b < c_bits (t (br_bits_of rb b)) -> br_pullbyte b = Some b' -> FInv14 b'.
  Proof.
    intros b b' Hlt Hp.
    destruct (cbt_pullbyte_fields b b' Hp) as [Hbits Hhold].
    destruct (Z.lt_ge_cases (br_bits b) 0) as [Hneg|Hnn].
    - left. lia.
    - right. rewrite Hbits.
      destruct (Z.lt_ge_cases (br_bits b) (c_bits (t (br_bits_of rb b')))) as [Hok|Hbad]; [lia|exfalso].
      pose proof Hpd as (Hrb & Hpd1 & _ & _).
      pose proof (cbt_idx_range14 b') as Hi'.
      pose proof (cbt_idx_range14 b) as Hi.
      assert (Hagree : br_bits_of rb b' mod 2 ^ br_bits b = br_bits_of rb b mod 2 ^ br_bits b).
      { rewrite (cbt_bits_of_mod rb b' Hrb), (cbt_bits_of_mod rb b Hrb).
        rewrite (cbt_mod2_mod2 (br_hold b') rb (br_bits b) Hrb Hnn).
        rewrite (cbt_mod2_mod2 (br_hold b) rb (br_bits b) Hrb Hnn).
        rewrite Hhold, Z.shiftl_mul_pow2 by exact Hnn.
        apply cbt_mod_add_pow2. lia. }
      pose proof (Hpd1 _ _ (br_bits b) Hi' Hi Hnn Hbad Hagree) as Heq.
      lia.
  Qed.

  Lemma fetch_go_lt14 : forall f b h b',
    FInv14 b -> inf_fetch_go f t rb b = FetchOk h b' ->
    (exists i, 0 <= i < 2 ^ rb /\ t i = h)
    /\ c_bits h <= br_bits b' /\ br_bits b' < Z.max 14 (c_bits h + 8).
  Proof.
    induction f as [|f IH]; intros b h b' Hinv Hgo;
      cbn [inf_fetch_go] in Hgo; [discriminate|].
    cbv zeta in Hgo. revert Hgo.
    match goal with
    | |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Hle
    end; intros Hgo.
    - apply Z.leb_le in Hle. injection Hgo as Hh Hb. subst h b'.
      pose proof Hpd as (Hrb & _ & Hw & _).
      pose proof (cbt_idx_range14 b) as Hi.
      pose proof (Hw _ Hi).
      split; [exists (br_bits_of rb b); split; [exact Hi | reflexivity] |].
      destruct Hinv; split; lia.
    - apply Z.leb_gt in Hle. revert Hgo.
      destruct (br_pullbyte b) as [b1|] eqn:Hp; intros Hgo; [|discriminate].
      exact (IH b1 h b' (finv14_pull b b1 Hle Hp) Hgo).
  Qed.
End FetchLoop14.

(* BITSROW8-BUILD: the K twin of Section FetchLoop14 (q7 ) *)
Section FetchLoopK.
  Variable KB : Z.
  Hypothesis HK : 8 <= KB /\ KB <= 39.
  Variable t : ztbl.
  Variable rb : Z.
  Hypothesis Hpd : TblPD t rb.

  Lemma cbt_idx_range_K : forall b, 0 <= br_bits_of rb b < 2 ^ rb.
  Proof. pose proof HK as HKu.
    intros b. pose proof Hpd as (Hrb & _).
    rewrite (cbt_bits_of_mod rb b Hrb). apply Z.mod_pos_bound, pow2_pos_z. exact Hrb.
  Qed.

  (** the loop invariant: either nothing was pulled yet, or the entry now selected is wider than bits - 8 *)
  Definition FInv_K (b : BR) : Prop :=
    br_bits b < KB \/ br_bits b - 8 < c_bits (t (br_bits_of rb b)).  (* F7B: the entry bound is < KB *)

  Lemma finv14_pull_K : forall b b',
    br_bits b < c_bits (t (br_bits_of rb b)) -> br_pullbyte b = Some b' -> FInv_K b'.
  Proof. pose proof HK as HKu.
    intros b b' Hlt Hp.
    destruct (cbt_pullbyte_fields b b' Hp) as [Hbits Hhold].
    destruct (Z.lt_ge_cases (br_bits b) 0) as [Hneg|Hnn].
    - left. lia.
    - right. rewrite Hbits.
      destruct (Z.lt_ge_cases (br_bits b) (c_bits (t (br_bits_of rb b')))) as [Hok|Hbad]; [lia|exfalso].
      pose proof Hpd as (Hrb & Hpd1 & _ & _).
      pose proof (cbt_idx_range_K b') as Hi'.
      pose proof (cbt_idx_range_K b) as Hi.
      assert (Hagree : br_bits_of rb b' mod 2 ^ br_bits b = br_bits_of rb b mod 2 ^ br_bits b).
      { rewrite (cbt_bits_of_mod rb b' Hrb), (cbt_bits_of_mod rb b Hrb).
        rewrite (cbt_mod2_mod2 (br_hold b') rb (br_bits b) Hrb Hnn).
        rewrite (cbt_mod2_mod2 (br_hold b) rb (br_bits b) Hrb Hnn).
        rewrite Hhold, Z.shiftl_mul_pow2 by exact Hnn.
        apply cbt_mod_add_pow2. lia. }
      pose proof (Hpd1 _ _ (br_bits b) Hi' Hi Hnn Hbad Hagree) as Heq.
      lia.
  Qed.

  Lemma fetch_go_lt_K : forall f b h b',
    FInv_K b -> inf_fetch_go f t rb b = FetchOk h b' ->
    (exists i, 0 <= i < 2 ^ rb /\ t i = h)
    /\ c_bits h <= br_bits b' /\ br_bits b' < Z.max KB (c_bits h + 8).
  Proof. pose proof HK as HKu.
    induction f as [|f IH]; intros b h b' Hinv Hgo;
      cbn [inf_fetch_go] in Hgo; [discriminate|].
    cbv zeta in Hgo. revert Hgo.
    match goal with
    | |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Hle
    end; intros Hgo.
    - apply Z.leb_le in Hle. injection Hgo as Hh Hb. subst h b'.
      pose proof Hpd as (Hrb & _ & Hw & _).
      pose proof (cbt_idx_range_K b) as Hi.
      pose proof (Hw _ Hi).
      split; [exists (br_bits_of rb b); split; [exact Hi | reflexivity] |].
      destruct Hinv; split; lia.
    - apply Z.leb_gt in Hle. revert Hgo.
      destruct (br_pullbyte b) as [b1|] eqn:Hp; intros Hgo; [|discriminate].
      exact (IH b1 h b' (finv14_pull_K b b1 Hle Hp) Hgo).
  Qed.
End FetchLoopK.

Section K_CfgBitsTblLeaf_fetch.
  Variable KB : Z.
  Hypothesis HK : 8 <= KB /\ KB <= 39.
Theorem fetch_lt_K : FETCH_LT_STMT_K KB.
Proof. pose proof HK as HKu.
  unfold FETCH_LT_STMT_K. intros t rb b h b' Hpd Hb _ Hf.
  unfold inf_fetch in Hf.
  exact (proj2 ((fetch_go_lt_K KB HK) t rb Hpd _ b h b' (or_introl Hb) Hf)).
Qed.

(** the entry a root fetch returns IS a root entry *)
Lemma fetch_root_entry_K : forall t rb b h b', TblPD t rb -> br_bits b < KB ->
  inf_fetch t rb b = FetchOk h b' -> exists i, 0 <= i < 2 ^ rb /\ t i = h.
Proof. pose proof HK as HKu.
  intros t rb b h b' Hpd Hb Hf. unfold inf_fetch in Hf.
  exact (proj1 ((fetch_go_lt_K KB HK) t rb Hpd _ b h b' (or_introl Hb) Hf)).
Qed.

End K_CfgBitsTblLeaf_fetch.

(** the landed names as the 14-instances *)
Theorem fetch_lt8 : FETCH_LT8_STMT.
Proof. exact (fetch_lt_K 14 ltac:(lia)). Qed.

Lemma fetch_root_entry : forall t rb b h b', TblPD t rb -> br_bits b < 14 ->
  inf_fetch t rb b = FetchOk h b' -> exists i, 0 <= i < 2 ^ rb /\ t i = h.
Proof. exact (fetch_root_entry_K 14 ltac:(lia)). Qed.

(* ######################################################################### *)
(* 3.  The level-2 fetch loop                                                 *)
(* ######################################################################### *)

(* bits14 v3: the tree's ORIGINAL precise second-level fetch-loop section, VERBATIM ( :209-:332) — F2Inv / f2inv_pull /
   fetch2_go_lt8 at the precise bound `br_bits b' < c_bits lst + c_bits h + 8` (cand11 fetch2_root_le :2541). Widened twins: Fetch2Loop14. *)
Section Fetch2Loop.
  Variable t : ztbl.
  Variable rb : Z.
  Variable lst : Code.
  Hypothesis Hpd : TblPD t rb.
  Hypothesis Hroot : exists i, 0 <= i < 2 ^ rb /\ t i = lst.
  Hypothesis Hop240 : Z.land (c_op lst) 240 = 0.
  Hypothesis Hopnn : 0 <= c_op lst.
  (** the degenerate op = 0 "pointer" (sub_dist's shape): its one fixed entry must not be negative-width *)
  Hypothesis Hop0 : c_op lst = 0 -> 0 <= c_bits (t (c_val lst)).

  Lemma cbt_cb_range : 1 <= c_bits lst <= rb.
  Proof.
    pose proof Hpd as (_ & _ & Hw & _). destruct Hroot as (i & Hi & Hti).
    rewrite <- Hti. exact (Hw i Hi).
  Qed.

  (** the sub index [BITS(cb + op) >> cb] is [(hold / 2^cb) mod 2^op] *)
  Lemma cbt_sidx_eq : forall b,
    Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst)
    = (br_hold b / 2 ^ c_bits lst) mod 2 ^ c_op lst.
  Proof.
    intros b. pose proof cbt_cb_range as Hcb.
    rewrite cbt_bits_of_mod by lia.
    rewrite Z.shiftr_div_pow2 by lia.
    rewrite Z.pow_add_r by lia.
    assert (Hp1 : 0 < 2 ^ c_bits lst) by (apply pow2_pos_z; lia).
    assert (Hp2 : 0 < 2 ^ c_op lst) by (apply pow2_pos_z; lia).
    rewrite Z.rem_mul_r by lia.
    rewrite (Z.mul_comm (2 ^ c_bits lst) (br_hold b / 2 ^ c_bits lst mod 2 ^ c_op lst)).
    rewrite Z.div_add by lia.
    rewrite (Z.div_small (br_hold b mod 2 ^ c_bits lst) (2 ^ c_bits lst)
               (Z.mod_pos_bound _ _ Hp1)).
    lia.
  Qed.

  Lemma cbt_sidx_range : forall b,
    0 <= Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst) < 2 ^ c_op lst.
  Proof. intros b. rewrite cbt_sidx_eq. apply Z.mod_pos_bound, pow2_pos_z. exact Hopnn. Qed.

  (** the SubPD half of TblPD, at this pointer *)
  Lemma cbt_subpd_view : c_op lst <> 0 ->
    RootPrefixDet (fun j => t (c_val lst + j)) (c_op lst)
    /\ (forall j, 0 <= j < 2 ^ c_op lst -> 1 <= c_bits (t (c_val lst + j))).
  Proof.
    intros Hnz. pose proof Hpd as (_ & _ & _ & Hs).
    destruct Hroot as (i & Hi & Hti).
    specialize (Hs i Hi). rewrite Hti in Hs. exact (Hs Hop240 Hnz).
  Qed.

  Lemma cbt_entry_nonneg : forall b,
    0 <= c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst))).
  Proof.
    intros b.
    destruct (Z.eq_dec (c_op lst) 0) as [Hz|Hnz].
    - rewrite cbt_sidx_eq, Hz, Z.pow_0_r, Z.mod_1_r, Z.add_0_r. exact (Hop0 Hz).
    - destruct (cbt_subpd_view Hnz) as [_ Hpos].
      pose proof (Hpos _ (cbt_sidx_range b)). lia.
  Qed.

  Definition F2Inv (b : BR) : Prop :=
    c_bits lst <= br_bits b
    /\ (br_bits b < c_bits lst + 8
        \/ br_bits b - 8
           < c_bits lst
             + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst)))).

  Lemma f2inv_pull : forall b b',
    F2Inv b ->
    br_bits b < c_bits lst
                + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst))) ->
    br_pullbyte b = Some b' -> F2Inv b'.
  Proof.
    intros b b' [Hcb _] Hlt Hp.
    pose proof cbt_cb_range as Hcbr.
    destruct (cbt_pullbyte_fields b b' Hp) as [Hbits Hhold].
    split; [lia|]. right. rewrite Hbits.
    destruct (Z.lt_ge_cases (br_bits b)
                (c_bits lst
                 + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst)))))
      as [Hok|Hbad]; [lia|exfalso].
    destruct (Z.eq_dec (c_op lst) 0) as [Hz|Hnz].
    - (* op = 0: the sub index is 0 before and after, the entry is fixed *)
      rewrite cbt_sidx_eq, Hz, Z.pow_0_r, Z.mod_1_r in Hlt.
      rewrite cbt_sidx_eq, Hz, Z.pow_0_r, Z.mod_1_r in Hbad.
      lia.
    - destruct (cbt_subpd_view Hnz) as [HR _].
      remember (br_bits b - c_bits lst) as k eqn:Hk.
      assert (Hk0 : 0 <= k) by lia.
      pose proof (cbt_sidx_range b) as Hi.
      pose proof (cbt_sidx_range b') as Hi'.
      assert (Hagree : Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst) mod 2 ^ k
                       = Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst) mod 2 ^ k).
      { rewrite (cbt_sidx_eq b'), (cbt_sidx_eq b).
        rewrite (cbt_mod2_mod2 (br_hold b' / 2 ^ c_bits lst) (c_op lst) k Hopnn Hk0).
        rewrite (cbt_mod2_mod2 (br_hold b / 2 ^ c_bits lst) (c_op lst) k Hopnn Hk0).
        rewrite Hhold, Z.shiftl_mul_pow2 by lia.
        replace (br_bits b) with (c_bits lst + k) by lia.
        rewrite cbt_div_shift by lia.
        apply cbt_mod_add_pow2. lia. }
      assert (Hbad' : c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst)))
                      <= k) by lia.
      pose proof (HR _ _ k Hi' Hi Hk0 Hbad' Hagree) as Heq.
      cbv beta in Heq. lia.
  Qed.

  Lemma fetch2_go_lt8 : forall f b h b',
    F2Inv b -> inf_fetch2_go f t lst b = FetchOk h b' ->
    c_bits lst + c_bits h <= br_bits b' /\ br_bits b' < c_bits lst + c_bits h + 8.
  Proof.
    induction f as [|f IH]; intros b h b' Hinv Hgo;
      cbn [inf_fetch2_go] in Hgo; [discriminate|].
    cbv zeta in Hgo. revert Hgo.
    match goal with
    | |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Hle
    end; intros Hgo.
    - apply Z.leb_le in Hle. injection Hgo as Hh Hb. subst h b'.
      pose proof (cbt_entry_nonneg b).
      destruct Hinv as [Hcb [H1|H1]]; split; lia.
    - apply Z.leb_gt in Hle. revert Hgo.
      destruct (br_pullbyte b) as [b1|] eqn:Hp; intros Hgo; [|discriminate].
      exact (IH b1 h b' (f2inv_pull b b1 Hinv Hle Hp) Hgo).
  Qed.
End Fetch2Loop.

Section Fetch2Loop14.
  Variable t : ztbl.
  Variable rb : Z.
  Variable lst : Code.
  Hypothesis Hpd : TblPD t rb.
  Hypothesis Hroot : exists i, 0 <= i < 2 ^ rb /\ t i = lst.
  Hypothesis Hop240 : Z.land (c_op lst) 240 = 0.
  Hypothesis Hopnn : 0 <= c_op lst.
  (** the degenerate op = 0 "pointer" (sub_dist's shape): its one fixed entry must not be negative-width *)
  Hypothesis Hop0 : c_op lst = 0 -> 0 <= c_bits (t (c_val lst)).

  Lemma cbt_cb_range14 : 1 <= c_bits lst <= rb.
  Proof.
    pose proof Hpd as (_ & _ & Hw & _). destruct Hroot as (i & Hi & Hti).
    rewrite <- Hti. exact (Hw i Hi).
  Qed.

  (** the sub index [BITS(cb + op) >> cb] is [(hold / 2^cb) mod 2^op] *)
  Lemma cbt_sidx_eq14 : forall b,
    Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst)
    = (br_hold b / 2 ^ c_bits lst) mod 2 ^ c_op lst.
  Proof.
    intros b. pose proof cbt_cb_range14 as Hcb.
    rewrite cbt_bits_of_mod by lia.
    rewrite Z.shiftr_div_pow2 by lia.
    rewrite Z.pow_add_r by lia.
    assert (Hp1 : 0 < 2 ^ c_bits lst) by (apply pow2_pos_z; lia).
    assert (Hp2 : 0 < 2 ^ c_op lst) by (apply pow2_pos_z; lia).
    rewrite Z.rem_mul_r by lia.
    rewrite (Z.mul_comm (2 ^ c_bits lst) (br_hold b / 2 ^ c_bits lst mod 2 ^ c_op lst)).
    rewrite Z.div_add by lia.
    rewrite (Z.div_small (br_hold b mod 2 ^ c_bits lst) (2 ^ c_bits lst)
               (Z.mod_pos_bound _ _ Hp1)).
    lia.
  Qed.

  Lemma cbt_sidx_range14 : forall b,
    0 <= Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst) < 2 ^ c_op lst.
  Proof. intros b. rewrite cbt_sidx_eq14. apply Z.mod_pos_bound, pow2_pos_z. exact Hopnn. Qed.

  (** the SubPD half of TblPD, at this pointer *)
  Lemma cbt_subpd_view14 : c_op lst <> 0 ->
    RootPrefixDet (fun j => t (c_val lst + j)) (c_op lst)
    /\ (forall j, 0 <= j < 2 ^ c_op lst -> 1 <= c_bits (t (c_val lst + j))).
  Proof.
    intros Hnz. pose proof Hpd as (_ & _ & _ & Hs).
    destruct Hroot as (i & Hi & Hti).
    specialize (Hs i Hi). rewrite Hti in Hs. exact (Hs Hop240 Hnz).
  Qed.

  Lemma cbt_entry_nonneg14 : forall b,
    0 <= c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst))).
  Proof.
    intros b.
    destruct (Z.eq_dec (c_op lst) 0) as [Hz|Hnz].
    - rewrite cbt_sidx_eq14, Hz, Z.pow_0_r, Z.mod_1_r, Z.add_0_r. exact (Hop0 Hz).
    - destruct (cbt_subpd_view14 Hnz) as [_ Hpos].
      pose proof (Hpos _ (cbt_sidx_range14 b)). lia.
  Qed.

  Definition F2Inv14 (b : BR) : Prop :=
    c_bits lst <= br_bits b
    /\ (br_bits b < Z.max 14 (c_bits lst + 8)
        \/ br_bits b - 8
           < c_bits lst
             + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst)))).

  Lemma f2inv14_pull : forall b b',
    F2Inv14 b ->
    br_bits b < c_bits lst
                + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst))) ->
    br_pullbyte b = Some b' -> F2Inv14 b'.
  Proof.
    intros b b' [Hcb _] Hlt Hp.
    pose proof cbt_cb_range14 as Hcbr.
    destruct (cbt_pullbyte_fields b b' Hp) as [Hbits Hhold].
    split; [lia|]. right. rewrite Hbits.
    destruct (Z.lt_ge_cases (br_bits b)
                (c_bits lst
                 + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst)))))
      as [Hok|Hbad]; [lia|exfalso].
    destruct (Z.eq_dec (c_op lst) 0) as [Hz|Hnz].
    - (* op = 0: the sub index is 0 before and after, the entry is fixed *)
      rewrite cbt_sidx_eq14, Hz, Z.pow_0_r, Z.mod_1_r in Hlt.
      rewrite cbt_sidx_eq14, Hz, Z.pow_0_r, Z.mod_1_r in Hbad.
      lia.
    - destruct (cbt_subpd_view14 Hnz) as [HR _].
      remember (br_bits b - c_bits lst) as k eqn:Hk.
      assert (Hk0 : 0 <= k) by lia.
      pose proof (cbt_sidx_range14 b) as Hi.
      pose proof (cbt_sidx_range14 b') as Hi'.
      assert (Hagree : Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst) mod 2 ^ k
                       = Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst) mod 2 ^ k).
      { rewrite (cbt_sidx_eq14 b'), (cbt_sidx_eq14 b).
        rewrite (cbt_mod2_mod2 (br_hold b' / 2 ^ c_bits lst) (c_op lst) k Hopnn Hk0).
        rewrite (cbt_mod2_mod2 (br_hold b / 2 ^ c_bits lst) (c_op lst) k Hopnn Hk0).
        rewrite Hhold, Z.shiftl_mul_pow2 by lia.
        replace (br_bits b) with (c_bits lst + k) by lia.
        rewrite cbt_div_shift by lia.
        apply cbt_mod_add_pow2. lia. }
      assert (Hbad' : c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst)))
                      <= k) by lia.
      pose proof (HR _ _ k Hi' Hi Hk0 Hbad' Hagree) as Heq.
      cbv beta in Heq. lia.
  Qed.

  Lemma fetch2_go_lt14 : forall f b h b',
    F2Inv14 b -> inf_fetch2_go f t lst b = FetchOk h b' ->
    c_bits lst + c_bits h <= br_bits b' /\ br_bits b' < Z.max 14 (c_bits lst + c_bits h + 8) /\ 0 <= c_bits h.
  Proof.
    induction f as [|f IH]; intros b h b' Hinv Hgo;
      cbn [inf_fetch2_go] in Hgo; [discriminate|].
    cbv zeta in Hgo. revert Hgo.
    match goal with
    | |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Hle
    end; intros Hgo.
    - apply Z.leb_le in Hle. injection Hgo as Hh Hb. subst h b'.
      pose proof (cbt_entry_nonneg14 b).
      destruct Hinv as [Hcb [H1|H1]]; (split; [lia | split; lia]).
    - apply Z.leb_gt in Hle. revert Hgo.
      destruct (br_pullbyte b) as [b1|] eqn:Hp; intros Hgo; [|discriminate].
      exact (IH b1 h b' (f2inv14_pull b b1 Hinv Hle Hp) Hgo).
  Qed.
End Fetch2Loop14.

(* BITSROW8-BUILD: the K twin of Section Fetch2Loop14 *)
Section Fetch2LoopK.
  Variable KB : Z.
  Hypothesis HK : 8 <= KB /\ KB <= 39.
  Variable t : ztbl.
  Variable rb : Z.
  Variable lst : Code.
  Hypothesis Hpd : TblPD t rb.
  Hypothesis Hroot : exists i, 0 <= i < 2 ^ rb /\ t i = lst.
  Hypothesis Hop240 : Z.land (c_op lst) 240 = 0.
  Hypothesis Hopnn : 0 <= c_op lst.
  (** the degenerate op = 0 "pointer" (sub_dist's shape): its one fixed entry must not be negative-width *)
  Hypothesis Hop0 : c_op lst = 0 -> 0 <= c_bits (t (c_val lst)).

  Lemma cbt_cb_range_K : 1 <= c_bits lst <= rb.
  Proof. pose proof HK as HKu.
    pose proof Hpd as (_ & _ & Hw & _). destruct Hroot as (i & Hi & Hti).
    rewrite <- Hti. exact (Hw i Hi).
  Qed.

  (** the sub index [BITS(cb + op) >> cb] is [(hold / 2^cb) mod 2^op] *)
  Lemma cbt_sidx_eq_K : forall b,
    Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst)
    = (br_hold b / 2 ^ c_bits lst) mod 2 ^ c_op lst.
  Proof. pose proof HK as HKu.
    intros b. pose proof cbt_cb_range_K as Hcb.
    rewrite cbt_bits_of_mod by lia.
    rewrite Z.shiftr_div_pow2 by lia.
    rewrite Z.pow_add_r by lia.
    assert (Hp1 : 0 < 2 ^ c_bits lst) by (apply pow2_pos_z; lia).
    assert (Hp2 : 0 < 2 ^ c_op lst) by (apply pow2_pos_z; lia).
    rewrite Z.rem_mul_r by lia.
    rewrite (Z.mul_comm (2 ^ c_bits lst) (br_hold b / 2 ^ c_bits lst mod 2 ^ c_op lst)).
    rewrite Z.div_add by lia.
    rewrite (Z.div_small (br_hold b mod 2 ^ c_bits lst) (2 ^ c_bits lst)
               (Z.mod_pos_bound _ _ Hp1)).
    lia.
  Qed.

  Lemma cbt_sidx_range_K : forall b,
    0 <= Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst) < 2 ^ c_op lst.
  Proof. pose proof HK as HKu. intros b. rewrite cbt_sidx_eq_K. apply Z.mod_pos_bound, pow2_pos_z. exact Hopnn. Qed.

  (** the SubPD half of TblPD, at this pointer *)
  Lemma cbt_subpd_view_K : c_op lst <> 0 ->
    RootPrefixDet (fun j => t (c_val lst + j)) (c_op lst)
    /\ (forall j, 0 <= j < 2 ^ c_op lst -> 1 <= c_bits (t (c_val lst + j))).
  Proof. pose proof HK as HKu.
    intros Hnz. pose proof Hpd as (_ & _ & _ & Hs).
    destruct Hroot as (i & Hi & Hti).
    specialize (Hs i Hi). rewrite Hti in Hs. exact (Hs Hop240 Hnz).
  Qed.

  Lemma cbt_entry_nonneg_K : forall b,
    0 <= c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst))).
  Proof. pose proof HK as HKu.
    intros b.
    destruct (Z.eq_dec (c_op lst) 0) as [Hz|Hnz].
    - rewrite cbt_sidx_eq_K, Hz, Z.pow_0_r, Z.mod_1_r, Z.add_0_r. exact (Hop0 Hz).
    - destruct (cbt_subpd_view_K Hnz) as [_ Hpos].
      pose proof (Hpos _ (cbt_sidx_range_K b)). lia.
  Qed.

  Definition F2Inv_K (b : BR) : Prop :=
    c_bits lst <= br_bits b
    /\ (br_bits b < Z.max KB (c_bits lst + 8)
        \/ br_bits b - 8
           < c_bits lst
             + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst)))).

  Lemma f2inv14_pull_K : forall b b',
    F2Inv_K b ->
    br_bits b < c_bits lst
                + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst))) ->
    br_pullbyte b = Some b' -> F2Inv_K b'.
  Proof. pose proof HK as HKu.
    intros b b' [Hcb _] Hlt Hp.
    pose proof cbt_cb_range_K as Hcbr.
    destruct (cbt_pullbyte_fields b b' Hp) as [Hbits Hhold].
    split; [lia|]. right. rewrite Hbits.
    destruct (Z.lt_ge_cases (br_bits b)
                (c_bits lst
                 + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst)))))
      as [Hok|Hbad]; [lia|exfalso].
    destruct (Z.eq_dec (c_op lst) 0) as [Hz|Hnz].
    - (* op = 0: the sub index is 0 before and after, the entry is fixed *)
      rewrite cbt_sidx_eq_K, Hz, Z.pow_0_r, Z.mod_1_r in Hlt.
      rewrite cbt_sidx_eq_K, Hz, Z.pow_0_r, Z.mod_1_r in Hbad.
      lia.
    - destruct (cbt_subpd_view_K Hnz) as [HR _].
      remember (br_bits b - c_bits lst) as k eqn:Hk.
      assert (Hk0 : 0 <= k) by lia.
      pose proof (cbt_sidx_range_K b) as Hi.
      pose proof (cbt_sidx_range_K b') as Hi'.
      assert (Hagree : Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst) mod 2 ^ k
                       = Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst) mod 2 ^ k).
      { rewrite (cbt_sidx_eq_K b'), (cbt_sidx_eq_K b).
        rewrite (cbt_mod2_mod2 (br_hold b' / 2 ^ c_bits lst) (c_op lst) k Hopnn Hk0).
        rewrite (cbt_mod2_mod2 (br_hold b / 2 ^ c_bits lst) (c_op lst) k Hopnn Hk0).
        rewrite Hhold, Z.shiftl_mul_pow2 by lia.
        replace (br_bits b) with (c_bits lst + k) by lia.
        rewrite cbt_div_shift by lia.
        apply cbt_mod_add_pow2. lia. }
      assert (Hbad' : c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b') (c_bits lst)))
                      <= k) by lia.
      pose proof (HR _ _ k Hi' Hi Hk0 Hbad' Hagree) as Heq.
      cbv beta in Heq. lia.
  Qed.

  Lemma fetch2_go_lt_K : forall f b h b',
    F2Inv_K b -> inf_fetch2_go f t lst b = FetchOk h b' ->
    c_bits lst + c_bits h <= br_bits b' /\ br_bits b' < Z.max KB (c_bits lst + c_bits h + 8) /\ 0 <= c_bits h.
  Proof. pose proof HK as HKu.
    induction f as [|f IH]; intros b h b' Hinv Hgo;
      cbn [inf_fetch2_go] in Hgo; [discriminate|].
    cbv zeta in Hgo. revert Hgo.
    match goal with
    | |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Hle
    end; intros Hgo.
    - apply Z.leb_le in Hle. injection Hgo as Hh Hb. subst h b'.
      pose proof (cbt_entry_nonneg_K b).
      destruct Hinv as [Hcb [H1|H1]]; (split; [lia | split; lia]).
    - apply Z.leb_gt in Hle. revert Hgo.
      destruct (br_pullbyte b) as [b1|] eqn:Hp; intros Hgo; [|discriminate].
      exact (IH b1 h b' (f2inv14_pull_K b b1 Hinv Hle Hp) Hgo).
  Qed.
End Fetch2LoopK.

Section K_CfgBitsTblLeaf_fetch2.
  Variable KB : Z.
  Hypothesis HK : 8 <= KB /\ KB <= 39.
(** the level-2 fetch bound with the two premises it needs: [0 <= c_op lst] and, for the degenerate
    op = 0 pointer, a non-negative width at its one fixed entry. *)
Theorem fetch2_lt_K_gen : forall t rb lst b h b', TblPD t rb ->
    (exists i, 0 <= i < 2 ^ rb /\ t i = lst) -> Z.land (c_op lst) 240 = 0 ->
    0 <= c_op lst -> (c_op lst = 0 -> 0 <= c_bits (t (c_val lst))) ->
    c_bits lst <= br_bits b -> br_bits b < Z.max KB (c_bits lst + 8) ->
    inf_fetch2 t lst b = FetchOk h b' ->
    c_bits lst + c_bits h <= br_bits b' /\ br_bits b' < Z.max KB (c_bits lst + c_bits h + 8) /\ 0 <= c_bits h.
Proof. pose proof HK as HKu.
  intros t rb lst b h b' Hpd Hroot H240 Hnn H0 Hlo Hhi Hf.
  unfold inf_fetch2 in Hf.
  exact ((fetch2_go_lt_K KB HK) t rb lst Hpd Hroot H240 Hnn H0 _ b h b' (conj Hlo (or_introl Hhi)) Hf).
Qed.

(** the level-2 fetch bound at a genuine pointer ([0 < c_op lst]) — the shape sub_len reaches, and the only shape a
    DIST root entry of an inflate_table output / distfix has under sub_dist (their root ops are never 0). *)
Theorem fetch2_lt_K_ptr : forall t rb lst b h b', TblPD t rb ->
    (exists i, 0 <= i < 2 ^ rb /\ t i = lst) -> Z.land (c_op lst) 240 = 0 -> 0 < c_op lst ->
    c_bits lst <= br_bits b -> br_bits b < Z.max KB (c_bits lst + 8) -> 0 <= br_hold b ->
    inf_fetch2 t lst b = FetchOk h b' ->
    c_bits lst + c_bits h <= br_bits b' /\ br_bits b' < Z.max KB (c_bits lst + c_bits h + 8) /\ 0 <= c_bits h.
Proof. pose proof HK as HKu.
  intros t rb lst b h b' Hpd Hroot H240 Hpos Hlo Hhi _ Hf.
  apply (fetch2_lt_K_gen t rb lst b h b' Hpd Hroot H240); [lia | intros Hz; lia | exact Hlo | exact Hhi | exact Hf].
Qed.

End K_CfgBitsTblLeaf_fetch2.

(** the landed names as the 14-instances *)
Theorem fetch2_lt8_gen : forall t rb lst b h b', TblPD t rb ->
    (exists i, 0 <= i < 2 ^ rb /\ t i = lst) -> Z.land (c_op lst) 240 = 0 ->
    0 <= c_op lst -> (c_op lst = 0 -> 0 <= c_bits (t (c_val lst))) ->
    c_bits lst <= br_bits b -> br_bits b < Z.max 14 (c_bits lst + 8) ->
    inf_fetch2 t lst b = FetchOk h b' ->
    c_bits lst + c_bits h <= br_bits b' /\ br_bits b' < Z.max 14 (c_bits lst + c_bits h + 8) /\ 0 <= c_bits h.
Proof. exact (fetch2_lt_K_gen 14 ltac:(lia)). Qed.

Theorem fetch2_lt8_ptr : forall t rb lst b h b', TblPD t rb ->
    (exists i, 0 <= i < 2 ^ rb /\ t i = lst) -> Z.land (c_op lst) 240 = 0 -> 0 < c_op lst ->
    c_bits lst <= br_bits b -> br_bits b < Z.max 14 (c_bits lst + 8) -> 0 <= br_hold b ->
    inf_fetch2 t lst b = FetchOk h b' ->
    c_bits lst + c_bits h <= br_bits b' /\ br_bits b' < Z.max 14 (c_bits lst + c_bits h + 8) /\ 0 <= c_bits h.
Proof. exact (fetch2_lt_K_ptr 14 ltac:(lia)). Qed.

(* ######################################################################### *)
(* 4.  The two-level decode                                                   *)
(* ######################################################################### *)

(** what the sub-table guard must certify about the root entries it accepts (see FINDINGS) *)
Definition SubGuardGen (sub : Code -> bool) (t : ztbl) (rb : Z) : Prop :=
  forall i, 0 <= i < 2 ^ rb -> sub (t i) = true ->
    Z.land (c_op (t i)) 240 = 0 /\ 0 <= c_op (t i)
    /\ (c_op (t i) = 0 -> 0 <= c_bits (t (c_val (t i)))).

Definition SubGuardPtr (sub : Code -> bool) (t : ztbl) (rb : Z) : Prop :=
  forall i, 0 <= i < 2 ^ rb -> sub (t i) = true -> Z.land (c_op (t i)) 240 = 0 /\ 0 < c_op (t i).

Lemma subguard_ptr_gen : forall sub t rb, SubGuardPtr sub t rb -> SubGuardGen sub t rb.
Proof.
  intros sub t rb H i Hi Hs. destruct (H i Hi Hs) as [H240 Hpos].
  split; [exact H240 | split; [lia | intros Hz; lia]].
Qed.

Lemma subguard_len_of_opnn : forall t rb,
  (forall i, 0 <= i < 2 ^ rb -> 0 <= c_op (t i)) -> SubGuardPtr sub_len t rb.
Proof.
  intros t rb Hnn i Hi Hs. unfold sub_len in Hs.
  apply andb_prop in Hs as [Hnz H240].
  apply negb_true_iff in Hnz. apply Z.eqb_neq in Hnz. apply Z.eqb_eq in H240.
  pose proof (Hnn i Hi). split; [exact H240 | lia].
Qed.

Lemma subguard_dist_of_oppos : forall t rb,
  (forall i, 0 <= i < 2 ^ rb -> 0 < c_op (t i)) -> SubGuardPtr sub_dist t rb.
Proof.
  intros t rb Hpos i Hi Hs. unfold sub_dist in Hs. apply Z.eqb_eq in Hs.
  split; [exact Hs | apply Hpos; exact Hi].
Qed.

Section K_CfgBitsTblLeaf_decode.
  Variable KB : Z.
  Hypothesis HK : 8 <= KB /\ KB <= 39.
Theorem decode_lt_K_gen : forall sub t rb b h b' nb, TblPD t rb -> SubGuardGen sub t rb ->
    br_bits b < KB -> inf_decode sub t rb b = DecOk h b' nb -> br_bits b' < KB.
Proof. pose proof HK as HKu.
  intros sub t rb b h b' nb Hpd Hg Hb Hd.
  unfold inf_decode in Hd. revert Hd.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Hf; intros Hd; [|discriminate|discriminate].
  destruct ((fetch_root_entry_K KB HK) t rb b h0 b0 Hpd Hb Hf) as (i & Hi & Hti).
  pose proof ((fetch_lt_K KB HK) t rb b h0 b0 Hpd Hb) as Hf8.
  (* F7B: the root entry's width row_K (1 <= c_bits h0) feeds the `< KB` drop arithmetic below *)
  assert (Hw0 : 1 <= c_bits h0 <= rb) by (pose proof Hpd as (_ & _ & Hw & _); rewrite <- Hti; exact (Hw i Hi)).
  cbv beta iota zeta in Hd. revert Hd.
  destruct (sub h0) eqn:Hs; intros Hd.
  - revert Hd.
    destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Hf2; intros Hd; [|discriminate|discriminate].
    cbv beta iota zeta in Hd. injection Hd as Hh Hb' Hnb. subst b'.
    specialize (Hg i Hi). rewrite Hti in Hg. specialize (Hg Hs). destruct Hg as (H240 & Hnn & H0).
    (* the root fetch's bound needs 0 <= br_hold b in the STMT shape; it is unused, so supply the loop lemma directly *)
    unfold inf_fetch in Hf.
    destruct (proj2 ((fetch_go_lt_K KB HK) t rb Hpd _ b h0 b0 (or_introl Hb) Hf)) as [Hlo Hhi].
    destruct ((fetch2_lt_K_gen KB HK) t rb h0 b0 h1 b1 Hpd (ex_intro _ i (conj Hi Hti)) H240 Hnn H0 Hlo Hhi Hf2)
      as [_ [H2 Hnn1]].
    rewrite !br_dropbits_bits. lia.
  - cbv beta iota zeta in Hd. injection Hd as Hh Hb' Hnb. subst b'.
    unfold inf_fetch in Hf.
    destruct (proj2 ((fetch_go_lt_K KB HK) t rb Hpd _ b h0 b0 (or_introl Hb) Hf)) as [Hlo Hhi].
    rewrite br_dropbits_bits. lia.
Qed.

Theorem decode_lt_K_ptr : forall sub t rb b h b' nb, TblPD t rb -> SubGuardPtr sub t rb ->
    br_bits b < KB -> 0 <= br_hold b -> inf_decode sub t rb b = DecOk h b' nb -> br_bits b' < KB.
Proof. pose proof HK as HKu.
  intros sub t rb b h b' nb Hpd Hg Hb _ Hd.
  exact (decode_lt_K_gen sub t rb b h b' nb Hpd (subguard_ptr_gen sub t rb Hg) Hb Hd).
Qed.

End K_CfgBitsTblLeaf_decode.

(** the landed names as the 14-instances *)
Theorem decode_lt8_gen : forall sub t rb b h b' nb, TblPD t rb -> SubGuardGen sub t rb ->
    br_bits b < 14 -> inf_decode sub t rb b = DecOk h b' nb -> br_bits b' < 14.
Proof. exact (decode_lt_K_gen 14 ltac:(lia)). Qed.

Theorem decode_lt8_ptr : forall sub t rb b h b' nb, TblPD t rb -> SubGuardPtr sub t rb ->
    br_bits b < 14 -> 0 <= br_hold b -> inf_decode sub t rb b = DecOk h b' nb -> br_bits b' < 14.
Proof. exact (decode_lt_K_ptr 14 ltac:(lia)). Qed.

(* ######################################################################### *)
(* 5.  The fixed tables: a decidable checker                                  *)
(* ######################################################################### *)

Definition cbt_zseq (n : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat n)).

Lemma cbt_zseq_in : forall n i, 0 <= i < n -> In i (cbt_zseq n).
Proof.
  intros n i Hi. unfold cbt_zseq. apply in_map_iff. exists (Z.to_nat i).
  split; [apply Z2Nat.id; lia |].
  apply in_seq. split; [apply Nat.le_0_l | rewrite Nat.add_0_l; apply Z2Nat.inj_lt; lia].
Qed.

Lemma cbt_forallb_zseq : forall (f : Z -> bool) n,
  forallb f (cbt_zseq n) = true -> forall i, 0 <= i < n -> f i = true.
Proof. intros f n H i Hi. rewrite forallb_forall in H. apply H, cbt_zseq_in, Hi. Qed.

(** row i: width in [1, rb] and the whole residue class of i at that width carries the same width *)
Definition cbt_rowb (t : ztbl) (rb i : Z) : bool :=
  (1 <=? c_bits (t i)) && (c_bits (t i) <=? rb) &&
  forallb (fun m => c_bits (t (i mod 2 ^ c_bits (t i) + m * 2 ^ c_bits (t i))) =? c_bits (t i))
          (cbt_zseq (2 ^ (rb - c_bits (t i)))).
Definition cbt_replb (t : ztbl) (rb : Z) : bool := forallb (cbt_rowb t rb) (cbt_zseq (2 ^ rb)).
(** no pointer-shaped root entry at all (the fixed tables have no sub-tables) *)
Definition cbt_nosubb (t : ztbl) (rb : Z) : bool :=
  forallb (fun i => negb (Z.land (c_op (t i)) 240 =? 0) || (c_op (t i) =? 0)) (cbt_zseq (2 ^ rb)).

Lemma cbt_replb_sound : forall t rb, 0 <= rb -> cbt_replb t rb = true ->
  (forall i, 0 <= i < 2 ^ rb -> 1 <= c_bits (t i) <= rb) /\ RootReplicated t rb.
Proof.
  intros t rb Hrb H.
  assert (Hrow : forall i, 0 <= i < 2 ^ rb -> cbt_rowb t rb i = true)
    by (apply cbt_forallb_zseq; exact H).
  assert (Hw : forall i, 0 <= i < 2 ^ rb -> 1 <= c_bits (t i) <= rb).
  { intros i Hi. specialize (Hrow i Hi). unfold cbt_rowb in Hrow.
    apply andb_prop in Hrow as [Hrow _]. apply andb_prop in Hrow as [H1 H2].
    apply Z.leb_le in H1, H2. lia. }
  split; [exact Hw|].
  intros i j Hi Hj Hmod.
  specialize (Hrow i Hi). unfold cbt_rowb in Hrow.
  apply andb_prop in Hrow as [_ Hrow].
  pose proof (Hw i Hi) as HL.
  assert (HpL : 0 < 2 ^ c_bits (t i)) by (apply pow2_pos_z; lia).
  assert (Hm : 0 <= j / 2 ^ c_bits (t i) < 2 ^ (rb - c_bits (t i))).
  { split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|].
    rewrite <- Z.pow_add_r by lia.
    replace (c_bits (t i) + (rb - c_bits (t i))) with rb by lia. lia. }
  pose proof (cbt_forallb_zseq _ _ Hrow (j / 2 ^ c_bits (t i)) Hm) as Hj'.
  apply Z.eqb_eq in Hj'.
  rewrite Hmod in Hj'.
  replace (j mod 2 ^ c_bits (t i) + j / 2 ^ c_bits (t i) * 2 ^ c_bits (t i)) with j in Hj'.
  - exact Hj'.
  - rewrite Z.mod_eq by lia. ring.
Qed.

Lemma cbt_nosubb_sound : forall t rb, cbt_nosubb t rb = true -> SubPD t rb.
Proof.
  intros t rb H i Hi H240 Hnz.
  pose proof (cbt_forallb_zseq _ _ H i Hi) as Hb.
  apply orb_prop in Hb as [Hb|Hb].
  - apply negb_true_iff in Hb. apply Z.eqb_neq in Hb. contradiction.
  - apply Z.eqb_eq in Hb. contradiction.
Qed.

Lemma cbt_tblpd_of_checks : forall t rb, 0 <= rb ->
  cbt_replb t rb = true -> cbt_nosubb t rb = true -> TblPD t rb.
Proof.
  intros t rb Hrb Hr Hn.
  destruct (cbt_replb_sound t rb Hrb Hr) as [Hw HR].
  split; [exact Hrb|]. split; [|split; [exact Hw | apply cbt_nosubb_sound; exact Hn]].
  apply root_repl_gives_prefixdet; [intros i Hi; apply Hw; exact Hi | exact HR].
Qed.

Theorem fix_tblpd : FIX_TBLPD_STMT.
Proof.
  unfold FIX_TBLPD_STMT. split.
  - apply cbt_tblpd_of_checks; [lia | vm_compute; reflexivity | vm_compute; reflexivity].
  - apply cbt_tblpd_of_checks; [lia | vm_compute; reflexivity | vm_compute; reflexivity].
Qed.

(* ######################################################################### *)
(* 6.  inflate_table outputs: the root half, and the sub half's interface     *)
(* ######################################################################### *)

Lemma it_model_bits_pos : forall ty lens codes root0 t0 out,
  1 <= root0 -> it_model ty lens codes root0 t0 = Some out -> o_ret out = 0 -> 1 <= o_bits out.
Proof.
  intros ty lens codes root0 t0 out Hr Hm Hret.
  unfold it_model in Hm. revert Hm.
  destruct (it_pre ty lens codes root0 t0) as [ | temp | | c st] eqn:Hpre; intros Hm.
  - injection Hm as <-. cbn [o_ret] in Hret. lia.
  - injection Hm as <-. cbn [o_bits]. lia.
  - injection Hm as <-. cbn [o_ret] in Hret. lia.
  - pose proof (it_pre_root_pos ty lens codes root0 t0 c st Hr Hpre) as Hx.
    revert Hm.
    destruct (it_loop (S (Z.to_nat codes)) c st) as [[st'|st'|tt]|] eqn:Hloop; intros Hm;
      try discriminate Hm.
    + injection Hm as <-. cbn [o_bits]. exact Hx.
    + injection Hm as <-. cbn [o_ret] in Hret. lia.
Qed.

(** the ROOT half of the it_model table facts: true as stated (no type/codes premise needed) *)
Theorem it_tblpd_root : forall ty lens codes root0 t0 out,
    0 <= codes -> (forall i, 0 <= i < codes -> 0 <= lens i <= 15) -> 1 <= root0 <= 15 ->
    it_model ty lens codes root0 t0 = Some out -> o_ret out = 0 ->
    0 <= o_bits out
    /\ RootPrefixDet (o_tbl out) (o_bits out)
    /\ (forall i, 0 <= i < 2 ^ o_bits out -> 1 <= c_bits (o_tbl out i) <= o_bits out).
Proof.
  intros ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hm Hret.
  split; [pose proof (it_model_bits_pos ty lens codes root0 t0 out ltac:(lia) Hm Hret); lia | split].
  - exact (it_prefixdet_root ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hm Hret).
  - exact (it_covers_root_pos ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hm Hret).
Qed.

(** the caller-side type/codes premise (it_wf's 4th conjunct): it is what makes every pointer-SHAPED root entry
    (op & 0xf0 = 0, op <> 0) a genuine sub-table pointer.  Without it (CT_CODES with a symbol >= 21, or any
    type outside {CODES, LENS, DISTS}) it_here writes [x_extra c (w - 20) = work (w - 20)] as op, which can be
    any small symbol index. *)
Definition ITWF (ty codes : Z) : Prop :=
  ty = CT_CODES /\ codes <= 19 \/ ty = CT_LENS /\ codes <= 288 \/ ty = CT_DISTS /\ codes <= 32.

(* ######################################################################### *)
(* S1.  Prefix Kraft mass at scale 2^15                                        *)
(* ######################################################################### *)

Lemma it_mass_snoc : forall n len cnt,
  it_mass (S n) len cnt = 2 * it_mass n len cnt + cnt (len + Z.of_nat n).
Proof.
  induction n as [|n IH]; intros len cnt.
  - cbn [it_mass]. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r, !Z.add_0_r. ring.
  - change (it_mass (S (S n)) len cnt)
      with (cnt len * 2 ^ Z.of_nat (S n) + it_mass (S n) (len + 1) cnt).
    rewrite IH.
    change (it_mass (S n) len cnt) with (cnt len * 2 ^ Z.of_nat n + it_mass n (len + 1) cnt).
    rewrite pow2_succ_nat, Nat2Z.inj_succ.
    replace (len + Z.succ (Z.of_nat n)) with (len + 1 + Z.of_nat n) by lia.
    ring.
Qed.

(** sum over l in [1, m] of cnt l * 2^(15 - l) *)
Definition pmass (m : Z) (cnt : zarr) : Z := it_mass (Z.to_nat m) 1 cnt * 2 ^ (15 - m).

Lemma pmass_0 : forall cnt, pmass 0 cnt = 0.
Proof. intros cnt. unfold pmass. change (Z.to_nat 0) with 0%nat. cbn [it_mass]. apply Z.mul_0_l. Qed.

Lemma pmass_succ : forall m cnt, 0 <= m <= 14 ->
  pmass (m + 1) cnt = pmass m cnt + cnt (m + 1) * 2 ^ (15 - (m + 1)).
Proof.
  intros m cnt Hm. unfold pmass.
  rewrite Z2Nat.inj_add by lia. change (Z.to_nat 1) with 1%nat. rewrite Nat.add_1_r.
  rewrite it_mass_snoc, Z2Nat.id by lia.
  replace (15 - m) with ((15 - (m + 1)) + 1) by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
  replace (1 + m) with (m + 1) by lia. ring.
Qed.

Lemma pmass_15 : forall cnt, pmass 15 cnt = it_mass 15%nat 1 cnt.
Proof. intros cnt. unfold pmass. change (Z.to_nat 15) with 15%nat. rewrite Z.sub_diag, Z.pow_0_r. ring. Qed.

Lemma pmass_dec : forall m cnt l, 1 <= l <= m -> m <= 15 ->
  pmass m (zset cnt l (cnt l - 1)) = pmass m cnt - 2 ^ (15 - l).
Proof.
  intros m cnt l Hl Hm. unfold pmass.
  rewrite (it_mass_dec (Z.to_nat m) 1 cnt l) by (rewrite Z2Nat.id; lia).
  rewrite Z2Nat.id by lia.
  rewrite Z.mul_sub_distr_r, <- Z.pow_add_r by lia.
  f_equal. f_equal. lia.
Qed.

Lemma pmass_ext : forall m a b, 0 <= m <= 15 ->
  (forall l, 1 <= l <= m -> a l = b l) -> pmass m a = pmass m b.
Proof.
  intros m a b Hm H. unfold pmass. f_equal. apply it_mass_ext.
  intros j Hj. apply H. rewrite Z2Nat.id in Hj; lia.
Qed.

Lemma pmass_zero_on : forall m cnt, 0 <= m <= 15 ->
  (forall l, 1 <= l <= m -> cnt l = 0) -> pmass m cnt = 0.
Proof.
  intros m cnt Hm H. unfold pmass. rewrite it_mass_zero_on; [ring|].
  intros j Hj. apply H. rewrite Z2Nat.id in Hj; lia.
Qed.

Lemma pmass_nonneg : forall m cnt, 0 <= m <= 15 ->
  (forall l, 1 <= l <= m -> 0 <= cnt l) -> 0 <= pmass m cnt.
Proof.
  intros m cnt Hm H. unfold pmass. apply Z.mul_nonneg_nonneg.
  - apply it_mass_nonneg. intros j Hj. apply H. rewrite Z2Nat.id in Hj; lia.
  - apply Z.pow_nonneg. lia.
Qed.

Lemma pmass_mono : forall m n cnt, 0 <= m <= n -> n <= 15 ->
  (forall l, 1 <= l <= n -> 0 <= cnt l) -> pmass m cnt <= pmass n cnt.
Proof.
  intros m n cnt Hmn Hn Hnn.
  assert (H : forall k, m + Z.of_nat k <= n -> pmass m cnt <= pmass (m + Z.of_nat k) cnt).
  { induction k as [|k IH]; intros Hk.
    - change (Z.of_nat 0) with 0. rewrite Z.add_0_r. lia.
    - rewrite Nat2Z.inj_succ in *.
      replace (m + Z.succ (Z.of_nat k)) with ((m + Z.of_nat k) + 1) by lia.
      rewrite pmass_succ by lia.
      pose proof (IH ltac:(lia)). pose proof (Hnn (m + Z.of_nat k + 1) ltac:(lia)).
      pose proof (Z.pow_nonneg 2 (15 - (m + Z.of_nat k + 1)) ltac:(lia)). nia. }
  specialize (H (Z.to_nat (n - m))). rewrite Z2Nat.id in H by lia.
  replace (m + (n - m)) with n in H by lia. apply H. lia.
Qed.

Lemma pmass_zero_above : forall m mx cnt, 0 <= mx <= m -> m <= 15 ->
  (forall l, mx < l <= 15 -> cnt l = 0) -> pmass m cnt = pmass mx cnt.
Proof.
  intros m mx cnt Hmx Hm Hz.
  assert (H : forall k, mx + Z.of_nat k <= 15 -> pmass (mx + Z.of_nat k) cnt = pmass mx cnt).
  { induction k as [|k IH]; intros Hk.
    - change (Z.of_nat 0) with 0. rewrite Z.add_0_r. reflexivity.
    - rewrite Nat2Z.inj_succ in *.
      replace (mx + Z.succ (Z.of_nat k)) with ((mx + Z.of_nat k) + 1) by lia.
      rewrite pmass_succ by lia. rewrite IH by lia. rewrite (Hz (mx + Z.of_nat k + 1)) by lia. ring. }
  specialize (H (Z.to_nat (m - mx))). rewrite Z2Nat.id in H by lia.
  replace (mx + (m - mx)) with m in H by lia. apply H. lia.
Qed.

(* ######################################################################### *)
(* S2.  it_subsz: the sub-table is sized so the remaining codes fill it        *)
(* ######################################################################### *)

Definition SubszOk (drop mx : Z) (cnt : zarr) (curr r : Z) : Prop :=
  curr <= r /\ r + drop <= mx /\ (r + drop = mx \/ 2 ^ (15 - drop) <= pmass (r + drop) cnt).

Lemma subsz_spec : forall n cnt drop mx curr left,
  0 <= drop -> 1 <= curr -> curr + drop <= mx -> mx <= 15 ->
  mx - drop - curr < Z.of_nat n ->
  left * 2 ^ (15 - drop - curr) = 2 ^ (15 - drop) - pmass (curr + drop - 1) cnt ->
  SubszOk drop mx cnt curr (it_subsz n cnt drop mx curr left).
Proof.
  induction n as [|n IH]; intros cnt drop mx curr left Hd Hc Hcm Hmx Hfuel Hinv.
  - exfalso. cbn in Hfuel. lia.
  - cbn [it_subsz].
    destruct (Z.ltb_spec (curr + drop) mx) as [Hlt|Hge].
    + destruct (Z.leb_spec (left - cnt (curr + drop)) 0) as [Hle|Hgt].
      * (* full: return curr *)
        split; [lia|]. split; [lia|]. right.
        pose proof (pmass_succ (curr + drop - 1) cnt ltac:(lia)) as Hsucc.
        replace (curr + drop - 1 + 1) with (curr + drop) in Hsucc by lia.
        assert (Hp : 0 < 2 ^ (15 - drop - curr)) by (apply pow2_pos_z; lia).
        assert (Hpow : 2 ^ (15 - (curr + drop)) = 2 ^ (15 - drop - curr)) by (f_equal; lia).
        rewrite Hsucc, Hpow.
        (* pmass (curr+drop) = 2^(15-drop) - (left - cnt) * 2^e  with  left - cnt <= 0 *)
        nia.
      * (* grow *)
        assert (Hinv' : (left - cnt (curr + drop)) * 2 * 2 ^ (15 - drop - (curr + 1))
                        = 2 ^ (15 - drop) - pmass (curr + 1 + drop - 1) cnt).
        { replace (curr + 1 + drop - 1) with (curr + drop - 1 + 1) by lia.
          rewrite pmass_succ by lia.
          replace (curr + drop - 1 + 1) with (curr + drop) by lia.
          assert (Hpow : 2 ^ (15 - drop - curr) = 2 * 2 ^ (15 - drop - (curr + 1))).
          { replace (15 - drop - curr) with (Z.succ (15 - drop - (curr + 1))) by lia.
            rewrite Z.pow_succ_r by lia. ring. }
          assert (Hpow2 : 2 ^ (15 - (curr + drop)) = 2 * 2 ^ (15 - drop - (curr + 1))).
          { replace (15 - (curr + drop)) with (Z.succ (15 - drop - (curr + 1))) by lia.
            rewrite Z.pow_succ_r by lia. ring. }
          rewrite Hpow in Hinv. rewrite Hpow2. nia. }
        destruct (IH cnt drop mx (curr + 1) ((left - cnt (curr + drop)) * 2)
                    Hd ltac:(lia) ltac:(lia) Hmx ltac:(lia) Hinv') as (H1 & H2 & H3).
        split; [lia | split; [exact H2 | exact H3]].
    + split; [lia | split; [lia | left; lia]].
Qed.

(* ######################################################################### *)
(* S3.  Views (shifted tables) and pointwise congruences                       *)
(* ######################################################################### *)

Definition view (t : ztbl) (base : Z) : ztbl := fun j => t (base + j).

Lemma it_fill_ext : forall n t1 t2 bi incr h,
  (forall j, t1 j = t2 j) -> forall j, it_fill n t1 bi incr h j = it_fill n t2 bi incr h j.
Proof.
  induction n as [|n IH]; intros t1 t2 bi incr h Hext j; cbn [it_fill]; [apply Hext|].
  apply IH. intros k. unfold tset.
  destruct (Z.eqb k (bi + Z.of_nat n * incr)); [reflexivity | apply Hext].
Qed.

Lemma view_tset : forall t base x h j, view (tset t (base + x) h) base j = tset (view t base) x h j.
Proof.
  intros t base x h j. unfold view, tset.
  destruct (Z.eqb_spec (base + j) (base + x)) as [E|E]; destruct (Z.eqb_spec j x) as [E'|E'];
    try reflexivity; exfalso; lia.
Qed.

Lemma it_fill_view : forall n t base bi incr h j,
  it_fill n t (base + bi) incr h (base + j) = it_fill n (view t base) bi incr h j.
Proof.
  induction n as [|n IH]; intros t base bi incr h j; cbn [it_fill]; [reflexivity|].
  replace (base + bi + Z.of_nat n * incr) with (base + (bi + Z.of_nat n * incr)) by ring.
  rewrite IH. apply it_fill_ext. intros k. apply view_tset.
Qed.

Lemma classdone_ext : forall root t1 t2 P,
  (forall j, t1 j = t2 j) -> ClassDone root t1 P -> ClassDone root t2 P.
Proof.
  intros root t1 t2 P Hext H i Hi Hu j Hj Hmod.
  rewrite <- (Hext i) in Hmod. rewrite <- (Hext i), <- (Hext j).
  exact (H i Hi Hu j Hj Hmod).
Qed.

Lemma covbelow_ext : forall root t1 t2 P,
  (forall j, t1 j = t2 j) -> CovBelow root t1 P -> CovBelow root t2 P.
Proof. intros root t1 t2 P Hext H j Hj Hu. rewrite <- (Hext j). exact (H j Hj Hu). Qed.

Lemma rootprefixdet_ext_on : forall root t1 t2,
  (forall j, 0 <= j < 2 ^ root -> t1 j = t2 j) -> RootPrefixDet t1 root -> RootPrefixDet t2 root.
Proof.
  intros root t1 t2 Hext H i j k Hi Hj Hk Hle Hmod.
  rewrite <- (Hext i Hi) in Hle. rewrite <- (Hext i Hi), <- (Hext j Hj).
  exact (H i j k Hi Hj Hk Hle Hmod).
Qed.

Lemma covbelow_zero : forall root t, 0 <= root <= 15 -> CovBelow root t 0.
Proof.
  intros root t Hr j Hj Hu.
  pose proof (zrev_nonneg (Z.to_nat root) j). pose proof (pow2_pos_z (15 - root) ltac:(lia)).
  exfalso. nia.
Qed.

(* ######################################################################### *)
(* S4.  Leaf entries are never pointer-shaped (under the it_wf type/codes premise) *)
(* ######################################################################### *)

Definition LeafOp (e : Code) : Prop := c_op e = 0 \/ Z.land (c_op e) 240 <> 0.

Lemma leaf_mkCodeT_0 : forall b v, LeafOp (mkCodeT 0 b v).
Proof. intros b v. left. reflexivity. Qed.

Lemma leaf_mkCodeT_64 : forall b v, LeafOp (mkCodeT 64 b v).
Proof. intros b v. right. intro H. vm_compute in H. discriminate H. Qed.

Lemma leaf_mkCodeT_96 : forall b v, LeafOp (mkCodeT (32 + 64) b v).
Proof. intros b v. right. intro H. vm_compute in H. discriminate H. Qed.

Definition ok_ext (e : Z) : bool :=
  (e =? 0) || ((0 <=? e) && (e <? 256) && negb (Z.land e 240 =? 0)).

Lemma ok_ext_leaf : forall e b v, ok_ext e = true -> LeafOp (mkCodeT e b v).
Proof.
  intros e b v H. unfold ok_ext in H. apply orb_prop in H as [H|H].
  - apply Z.eqb_eq in H. subst e. apply leaf_mkCodeT_0.
  - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply negb_true_iff in H3. apply Z.eqb_neq in H3.
    right. unfold mkCodeT. cbn [c_op]. rewrite u8_id by lia. exact H3.
Qed.

Lemma zlist_ok_ext : forall l, forallb ok_ext (0 :: l) = true -> forall i, ok_ext (zlist l i) = true.
Proof.
  intros l H i. rewrite forallb_forall in H. unfold zlist.
  destruct (nth_in_or_default (Z.to_nat i) l 0) as [Hin | Heq].
  - apply H. right. exact Hin.
  - rewrite Heq. apply H. left. reflexivity.
Qed.

Lemma lext_ok : forallb ok_ext (0 :: lext_l) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dext_ok : forallb ok_ext (0 :: dext_l) = true.
Proof. vm_compute. reflexivity. Qed.

Definition CtxLeafOk (c : ItCtx) : Prop :=
  (x_match c = 20 /\ forall j, x_work c j < 19)
  \/ (x_match c = 257 /\ x_extra c = lext)
  \/ (x_match c = 0 /\ x_extra c = dext).

Lemma it_here_leaf : forall c st, CtxLeafOk c -> LeafOp (it_here c st).
Proof.
  intros c st Hc. unfold it_here. cbv zeta.
  destruct (Z.ltb_spec (x_work c (s_sym st) + 1) (x_match c)) as [Hlt|Hge].
  - apply leaf_mkCodeT_0.
  - destruct (Z.leb_spec (x_match c) (x_work c (s_sym st))) as [Hle|Hgt].
    + destruct Hc as [[Hm Hw] | [[Hm He] | [Hm He]]].
      * exfalso. specialize (Hw (s_sym st)). lia.
      * rewrite He. unfold lext. apply ok_ext_leaf. apply zlist_ok_ext. exact lext_ok.
      * rewrite He. unfold dext. apply ok_ext_leaf. apply zlist_ok_ext. exact dext_ok.
    + apply leaf_mkCodeT_96.
Qed.

Lemma it_sort_work_lt : forall n i lens offs work B,
  (forall j, work j < B) -> i + Z.of_nat n <= B ->
  forall j, snd (it_sort n i lens offs work) j < B.
Proof.
  induction n as [|n IH]; intros i lens offs work B Hw Hb j; cbn [it_sort]; cbv zeta.
  - cbn [snd]. apply Hw.
  - rewrite Nat2Z.inj_succ in Hb.
    destruct (Z.eqb (lens i) 0).
    + apply IH; [exact Hw | lia].
    + apply IH; [| lia].
      intro j'. unfold zset. destruct (Z.eqb j' (offs (lens i))); [lia | apply Hw].
Qed.

Lemma sw_work_lt : forall lens codes j, 0 <= codes -> sw_work lens codes j < Z.max 1 codes.
Proof.
  intros lens codes j Hc. unfold sw_work.
  apply it_sort_work_lt; [intros k; unfold zzero, zconst; lia | rewrite Z2Nat.id; lia].
Qed.

Lemma cbt_prego_inj_c : forall c1 st1 c2 st2, PreGo c1 st1 = PreGo c2 st2 -> c1 = c2.
Proof. intros c1 st1 c2 st2 H. injection H as H _. exact H. Qed.

Lemma it_pre_go_ctx : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st ->
  x_type c = ty /\ x_codes c = codes
  /\ x_match c = (if Z.eqb ty CT_LENS then 257 else if Z.eqb ty CT_DISTS then 0 else 20)
  /\ x_extra c = (if Z.eqb ty CT_LENS then lext else if Z.eqb ty CT_DISTS then dext else x_work c)
  /\ x_work c = sw_work lens codes
  /\ s_used st = Z.shiftl 1 (x_root c) /\ s_curr st = x_root c /\ s_next st = 0 /\ s_drop st = 0.
Proof.
  intros ty lens codes root0 t0 c st H.
  unfold it_pre in H. cbv zeta in H.
  destruct (Z.eqb (it_findmax 15%nat MAXBITS (it_count (Z.to_nat codes) 0 lens zzero)) 0);
    [discriminate H|].
  destruct (it_kraft 15%nat 1 1 (it_count (Z.to_nat codes) 0 lens zzero)) as [lft|];
    [|discriminate H].
  destruct (it_incomplete ty lft _); [discriminate H|].
  destruct (it_enough ty _); [discriminate H|].
  pose proof (cbt_prego_inj_c _ _ _ _ H) as Hc. pose proof (prego_inj_st _ _ _ _ H) as Hst.
  rewrite <- Hc, <- Hst.
  cbn [x_type x_codes x_match x_extra x_work x_root s_used s_curr s_next s_drop].
  repeat split; reflexivity.
Qed.

Lemma ctx_leaf_of_wf : forall ty lens codes root0 t0 c st,
  0 <= codes -> ITWF ty codes ->
  it_pre ty lens codes root0 t0 = PreGo c st -> CtxLeafOk c.
Proof.
  intros ty lens codes root0 t0 c st Hcodes Hwf Hpre.
  destruct (it_pre_go_ctx ty lens codes root0 t0 c st Hpre) as (Hty & Hcod & Hm & He & Hw & _).
  unfold CtxLeafOk, ITWF, CT_CODES, CT_LENS, CT_DISTS in *.
  destruct Hwf as [[Hty0 Hc] | [[Hty0 Hc] | [Hty0 Hc]]]; subst ty; cbn in Hm, He.
  - left. split; [exact Hm|]. intros j. rewrite Hw.
    pose proof (sw_work_lt lens codes j Hcodes). lia.
  - right; left. split; [exact Hm | exact He].
  - right; right. split; [exact Hm | exact He].
Qed.

(* ######################################################################### *)
(* S5.  The full field shape of an ItCont step                                 *)
(* ######################################################################### *)

Definition FILL (c : ItCtx) (st : ItSt) : ztbl :=
  it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
          (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
          (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st).

Definition ContFields (c : ItCtx) (st st' : ItSt) : Prop :=
  s_huff st' = it_rev_incr (s_huff st) (s_len st)
  /\ s_count st' = zset (s_count st) (s_len st) (s_count st (s_len st) - 1)
  /\ ( (s_tbl st' = FILL c st /\ s_next st' = s_next st /\ s_curr st' = s_curr st
        /\ s_drop st' = s_drop st /\ s_low st' = s_low st /\ s_used st' = s_used st
        /\ (s_len st' <= x_root c \/ Z.land (s_huff st') (x_mask c) = s_low st))
     \/ (exists curr',
          s_tbl st' = tset (FILL c st) (s_low st')
                        (mkCodeT curr' (x_root c) (s_next st + Z.shiftl 1 (s_curr st)))
          /\ s_next st' = s_next st + Z.shiftl 1 (s_curr st)
          /\ s_curr st' = curr'
          /\ s_drop st' = (if Z.eqb (s_drop st) 0 then x_root c else s_drop st)
          /\ s_low st' = Z.land (s_huff st') (x_mask c)
          /\ s_used st' = s_used st + Z.shiftl 1 curr'
          /\ x_root c < s_len st'
          /\ Z.land (s_huff st') (x_mask c) <> s_low st
          /\ curr' = it_subsz 16%nat (s_count st') (s_drop st') (x_max c)
                       (s_len st' - s_drop st') (Z.shiftl 1 (s_len st' - s_drop st'))) ).

Lemma cont_fields : forall c st st', it_step c st = ItCont st' -> ContFields c st st'.
Proof.
  intros c st st' Hstep. unfold it_step in Hstep. cbv zeta in Hstep.
  set (cnt1 := zset (s_count st) (s_len st) (s_count st (s_len st) - 1)) in *.
  set (huff1 := it_rev_incr (s_huff st) (s_len st)) in *.
  unfold ContFields, FILL.
  destruct (Z.eqb (cnt1 (s_len st)) 0) eqn:Hhit.
  - destruct (Z.eqb (s_len st) (x_max c)) eqn:Hmxeq; cbn [andb] in Hstep; [discriminate Hstep|].
    destruct (Z.ltb (x_root c) (x_lens c (x_work c (s_sym st + 1)))) eqn:Hgt.
    + destruct (Z.eqb (Z.land huff1 (x_mask c)) (s_low st)) eqn:Hsame; cbn [andb negb] in Hstep.
      * injection Hstep as Hst'. subst st'.
        cbn [s_huff s_count s_tbl s_next s_curr s_drop s_low s_used s_len].
        split; [reflexivity | split; [reflexivity | left]].
        repeat split; try reflexivity. right. apply Z.eqb_eq. exact Hsame.
      * match type of Hstep with
        | (if it_enough _ (_ + Z.shiftl 1 ?cv) then _ else _) = _ =>
            remember cv as curr' eqn:Hcurr'
        end.
        match type of Hstep with
        | (if ?b then _ else _) = _ => remember b as en eqn:Hen; destruct en
        end; [discriminate Hstep|].
        injection Hstep as Hst'. subst st'.
        cbn [s_huff s_count s_tbl s_next s_curr s_drop s_low s_used s_len].
        split; [reflexivity | split; [reflexivity | right]].
        exists curr'. repeat split; try reflexivity.
        -- apply Z.ltb_lt. exact Hgt.
        -- apply Z.eqb_neq. exact Hsame.
        -- exact Hcurr'.
    + cbn [andb] in Hstep. injection Hstep as Hst'. subst st'.
      cbn [s_huff s_count s_tbl s_next s_curr s_drop s_low s_used s_len].
      split; [reflexivity | split; [reflexivity | left]].
      repeat split; try reflexivity. left. apply Z.ltb_ge. exact Hgt.
  - cbn [andb] in Hstep.
    destruct (Z.ltb (x_root c) (s_len st)) eqn:Hgt.
    + destruct (Z.eqb (Z.land huff1 (x_mask c)) (s_low st)) eqn:Hsame; cbn [andb negb] in Hstep.
      * injection Hstep as Hst'. subst st'.
        cbn [s_huff s_count s_tbl s_next s_curr s_drop s_low s_used s_len].
        split; [reflexivity | split; [reflexivity | left]].
        repeat split; try reflexivity. right. apply Z.eqb_eq. exact Hsame.
      * match type of Hstep with
        | (if it_enough _ (_ + Z.shiftl 1 ?cv) then _ else _) = _ =>
            remember cv as curr' eqn:Hcurr'
        end.
        match type of Hstep with
        | (if ?b then _ else _) = _ => remember b as en eqn:Hen; destruct en
        end; [discriminate Hstep|].
        injection Hstep as Hst'. subst st'.
        cbn [s_huff s_count s_tbl s_next s_curr s_drop s_low s_used s_len].
        split; [reflexivity | split; [reflexivity | right]].
        exists curr'. repeat split; try reflexivity.
        -- apply Z.ltb_lt. exact Hgt.
        -- apply Z.eqb_neq. exact Hsame.
        -- exact Hcurr'.
    + cbn [andb] in Hstep. injection Hstep as Hst'. subst st'.
      cbn [s_huff s_count s_tbl s_next s_curr s_drop s_low s_used s_len].
      split; [reflexivity | split; [reflexivity | left]].
      repeat split; try reflexivity. left. apply Z.ltb_ge. exact Hgt.
Qed.

(* ######################################################################### *)
(* S6.  The sub-table invariant                                                *)
(* ######################################################################### *)

(** the position at which root prefix [p]'s unit starts *)
Definition ustart (R p : Z) : Z := zrev (Z.to_nat R) p * 2 ^ (15 - R).

(** a root entry whose unit is done: a leaf, or a genuine pointer whose sub-table lies in [2^R, nx) and is
    prefix-deterministic with positive widths *)
Definition PtrOk (R nx : Z) (t : ztbl) (i : Z) : Prop :=
  LeafOp (t i)
  \/ (0 < c_op (t i) /\ 2 ^ R <= c_val (t i) /\ c_val (t i) + 2 ^ c_op (t i) <= nx
      /\ RootPrefixDet (view t (c_val (t i))) (c_op (t i))
      /\ (forall j, 0 <= j < 2 ^ c_op (t i) -> 1 <= c_bits (t (c_val (t i) + j)))).

Definition DonePtrs (R nx : Z) (t : ztbl) (P : Z) : Prop :=
  forall i, 0 <= i < 2 ^ R -> UnitDone R i P -> PtrOk R nx t i.

Definition SubSt (c : ItCtx) (cnt0 : zarr) (st : ItSt) : Prop :=
  DonePtrs (x_root c) (s_next st) (s_tbl st) (Pos (it_mass 15%nat 1 cnt0) st)
  /\ s_next st + 2 ^ s_curr st = s_used st
  /\ ( (s_len st <= x_root c /\ s_used st = 2 ^ x_root c)
       \/ (x_root c < s_len st
           /\ c_op (s_tbl st (s_low st)) = s_curr st
           /\ c_val (s_tbl st (s_low st)) = s_next st
           /\ 1 <= s_curr st /\ s_curr st + x_root c <= x_max c
           /\ ClassDone (s_curr st) (view (s_tbl st) (s_next st))
                ((Pos (it_mass 15%nat 1 cnt0) st - ustart (x_root c) (s_low st)) * 2 ^ x_root c)
           /\ CovBelow (s_curr st) (view (s_tbl st) (s_next st))
                ((Pos (it_mass 15%nat 1 cnt0) st - ustart (x_root c) (s_low st)) * 2 ^ x_root c)
           /\ ustart (x_root c) (s_low st) + 2 ^ (15 - x_root c) - Pos (it_mass 15%nat 1 cnt0) st
              <= pmass (s_curr st + x_root c) (s_count st)
           /\ s_used st <= 2 ^ x_root c
                           + (zrev (Z.to_nat (x_root c)) (s_low st) + 1) * 2 ^ (x_max c - x_root c)) ).

Lemma ptrok_ext : forall R nx nx' t1 t2 i, nx <= nx' -> t1 i = t2 i ->
  (forall j, 2 ^ R <= j < nx -> t1 j = t2 j) -> PtrOk R nx t1 i -> PtrOk R nx' t2 i.
Proof.
  intros R nx nx' t1 t2 i Hnx Hi Hreg [Hleaf | (Hop & Hlo & Hhi & HR & Hpos)].
  - left. rewrite <- Hi. exact Hleaf.
  - right. rewrite <- Hi.
    assert (Hp : 0 < 2 ^ c_op (t1 i)) by (apply pow2_pos_z; lia).
    split; [exact Hop | split; [exact Hlo | split; [lia |]]].
    split.
    + apply (rootprefixdet_ext_on _ (view t1 (c_val (t1 i)))); [| exact HR].
      intros j Hj. unfold view. apply Hreg. lia.
    + intros j Hj. rewrite <- Hreg by lia. exact (Hpos j Hj).
Qed.

Lemma view_fill : forall n t base bi incr h j,
  view (it_fill n t (base + bi) incr h) base j = it_fill n (view t base) bi incr h j.
Proof.
  intros n t base bi incr h j.
  change (view (it_fill n t (base + bi) incr h) base j) with (it_fill n t (base + bi) incr h (base + j)).
  apply it_fill_view.
Qed.

(** the split of the position link at a phase-2 state: P = (unit start of low) + (sub position) *)
Lemma pos_split : forall R len huff,
  1 <= R -> R < len -> len <= 15 -> 0 <= huff < 2 ^ len ->
  zrev (Z.to_nat len) huff * 2 ^ (15 - len)
  = ustart R (huff mod 2 ^ R) + zrev (Z.to_nat (len - R)) (huff / 2 ^ R) * 2 ^ (15 - len).
Proof.
  intros R len huff HR Hrl Hlen Hhuff.
  assert (HpR : 0 < 2 ^ R) by (apply pow2_pos_z; lia).
  set (a := huff mod 2 ^ R). set (b := huff / 2 ^ R).
  assert (Ha : 0 <= a < 2 ^ Z.of_nat (Z.to_nat R))
    by (rewrite Z2Nat.id by lia; apply Z.mod_pos_bound; exact HpR).
  assert (Hab : a + b * 2 ^ R = huff).
  { unfold a, b. pose proof (Z.div_mod huff (2 ^ R) ltac:(lia)) as Hdm.
    rewrite Z.mul_comm in Hdm. lia. }
  assert (Hz : zrev (Z.to_nat len) huff
               = zrev (Z.to_nat R) a * 2 ^ (len - R) + zrev (Z.to_nat (len - R)) b).
  { pose proof (zrev_split (Z.to_nat R) (Z.to_nat (len - R)) a b Ha) as Hs.
    rewrite !Z2Nat.id in Hs by lia.
    rewrite <- Z2Nat.inj_add in Hs by lia.
    replace (R + (len - R)) with len in Hs by lia.
    rewrite Hab in Hs. exact Hs. }
  rewrite Hz. unfold ustart.
  rewrite Z.mul_add_distr_r, <- Z.mul_assoc, <- Z.pow_add_r by lia.
  replace (len - R + (15 - len)) with (15 - R) by lia.
  reflexivity.
Qed.

(* ######################################################################### *)
(* S7.  What one fill does to the sub-table invariant                          *)
(* ######################################################################### *)

Ltac sub_intro Hctx Hinv :=
  destruct Hctx as (Hroot & Hmask & Hmx & Hmxnz & Hmxz & Hnn & Hcodes & Hlens & Hcnt0 & Hwork
                    & Hupper & Hcase & Hrootmx);
  destruct Hinv as (Hlen & Hhuff & HwinL & HwinU & Hcnt & Hpos & Hcov & Hphase).

(** phase 1: the fill is the root class of huff *)
Lemma fill_phase1 : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> s_len st <= x_root c ->
  FILL c st = it_fill (Z.to_nat (2 ^ (x_root c - s_len st))) (s_tbl st) (s_huff st) (2 ^ s_len st) (it_here c st).
Proof.
  intros c cnt0 st Hctx Hinv Hle. sub_intro Hctx Hinv.
  destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & Hrl & _)]; [| exfalso; lia].
  unfold FILL. rewrite Hd, Hc, Hnx, Z.shiftr_0_r, Z.sub_0_r, Z.add_0_l.
  rewrite (shiftl1 (s_len st)) by lia. rewrite (shiftl1 (x_root c)) by lia.
  rewrite <- Z.pow_sub_r by lia. reflexivity.
Qed.

(** phase 2: the sizing invariant forces the code to fit the current sub-table *)
Lemma sub_len_le_curr : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> SubSt c cnt0 st ->
  x_root c < s_len st -> s_len st - x_root c <= s_curr st.
Proof.
  intros c cnt0 st Hctx Hinv Hsub Hrl. sub_intro Hctx Hinv.
  destruct Hsub as (Hdone & Hused & [(Hlr & _) | (_ & Hop & Hval & Hc1 & Hcm & Hcd & Hcb & Hsz & Hub)]);
    [exfalso; lia|].
  destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & _ & Hnx & Hlow & Hlb)]; [exfalso; lia|].
  (* P is inside the unit of low *)
  assert (Hin : Pos (it_mass 15%nat 1 cnt0) st < ustart (x_root c) (s_low st) + 2 ^ (15 - x_root c)).
  { rewrite Hpos, Hlow. unfold ustart.
    pose proof (pos_in_root_unit_z (x_root c) (s_len st) (s_huff st) ltac:(lia) ltac:(lia) Hhuff). lia. }
  destruct (Z.le_gt_cases (s_len st - x_root c) (s_curr st)) as [Hok|Hbad]; [exact Hok | exfalso].
  assert (Hz : pmass (s_curr st + x_root c) (s_count st) = 0).
  { apply pmass_zero_on; [lia|]. intros l Hl. rewrite (Hcnt l ltac:(lia)).
    destruct (Z.ltb_spec l (s_len st)) as [H1|H1]; [reflexivity | lia]. }
  lia.
Qed.

Lemma fill_phase2 : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> SubSt c cnt0 st ->
  x_root c < s_len st ->
  FILL c st = it_fill (Z.to_nat (2 ^ (s_curr st - (s_len st - x_root c)))) (s_tbl st)
                (s_next st + s_huff st / 2 ^ x_root c) (2 ^ (s_len st - x_root c)) (it_here c st).
Proof.
  intros c cnt0 st Hctx Hinv Hsub Hrl.
  pose proof (sub_len_le_curr c cnt0 st Hctx Hinv Hsub Hrl) as Hlc.
  sub_intro Hctx Hinv.
  destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & _ & Hnx & Hlow & Hlb)]; [exfalso; lia|].
  unfold FILL. rewrite Hd.
  rewrite (shiftl1 (s_curr st)) by lia. rewrite (shiftl1 (s_len st - x_root c)) by lia.
  rewrite <- Z.pow_sub_r by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

(** phase 2: where the position sits relative to the current unit *)
Lemma sub_pos_facts : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> x_root c < s_len st ->
  Pos (it_mass 15%nat 1 cnt0) st
  = ustart (x_root c) (s_low st)
    + zrev (Z.to_nat (s_len st - x_root c)) (s_huff st / 2 ^ x_root c) * 2 ^ (15 - s_len st)
  /\ 0 <= s_huff st / 2 ^ x_root c < 2 ^ (s_len st - x_root c)
  /\ ustart (x_root c) (s_low st) <= Pos (it_mass 15%nat 1 cnt0) st
  /\ Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st)
     <= ustart (x_root c) (s_low st) + 2 ^ (15 - x_root c).
Proof.
  ltac2:(KReplay.run1z (kr_t_CfgBitsTblLeaf ()) [] "#,%Ap%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g001PS10g002ig004Hf2f1O2g005^f3!s3$3g0072S11g007NS12f4O1g008mS13f2O!sU%:KS14Q14g00:fS15g00;BS16g00;`S17O1Q12f5O1O2Q15!s2&Q!sF$<ES18Q!s%&7O1O1S19O1S1:O1S1;O2O2!t#%<jS1<g00=DS1=g00=bS1>f5!t\$?AS1?g00?^S1@!s~%@;S1A!sx+B!tN-6!s<%2O3Q!u'$!t`$!s;%g00@`S1C!ty-!s2$Q!tW/B>S1DQ1<Q1=f4!sG&!sa$BWS1EO3O1!s{$=!s+$1Q1Cf6O1f0!sv$f0!sq$S1FO2!si&6f1O1Q1EO3pB1000i201lpB1120!sn-!tq+f0O2S1GQ1FO2S1H!s@$E!sk%O2!sh%!sc-5Q1Eg00C5S1I!uK'!sz/E!su%JQ11f0Q1If6!v8$2!sc/DUS1Kf7f1O2S1L!v5&L!v1&!u&'11i!tE$!ur%<Q10f4g00F4S1MQ1K!vc%!tQ&!w?&<Q!z9$GJS1N!x6&HiS1O!sU:5g00J@S1Pg00KTS1QQ!s%Lg00L3S1RO1!s$,S1SO1S1TO1S1UO1S1VO1S1W!sA%X!sJ'Y!w=+4O3S1ZQ1@Q1B!x2&[!y$'LRS1\!x=%Q1ZQ1[!uX,=!yX+!z5&3!sN-!sr%6Q1AQ19!t?%]O2S1^O3!wK%!|9,!zQ&!s$9!t;+g00LlS1_Q1PQ!u2-5O3f4O2S1`g00N=S1ag00NZS1bQ12f6!wA$P1S1cf4O!xT$dg00QOS1eg00QlS1fg00S<S1gQ1?Q13f4!~/%!yC$S1h!sg$S\S1ig00T9S1j!sH%!uV%!sN&O2S1kO2!s<'?Q1;!sq&!sB%l!uB$!}J/EQ!sW%1Q1k!s]'h!uh-5Q1dQ1`!vG&aQ1`Q1lO2!s1$d!t61!tR+!s$,f2!|g1Q12f7!#4P,7!~U/!w{'>f8O1!s{$!uR'8!#3[CQ1C!sL'5!s2&!t#/!#3Q&7!sN'!~k%!#3L49!#3L&!#3B+9!#3B1!#3=0!~{'9!~{>Q1I!tk'!t<+!~l,9!~l2Q1Kf:!~g%m!uF&m!~g0!~b37Q!~]%!uj$!t8&!~]-Q1N!sA%O!sK:5!{027O3S1nQ!}1&Q!}+,n!}+58!}+7nQ!|l28!wg-!s$9!xm09!xm29!xmH9!xm-9!xm98!sN'!xm;:!xm5:!xmH:!xmB9!xm<:!xm6;!xm%o!uF&o!xm@8!xm&!uj$!ye'!xm19!xm+!sK6!xm38O3S1p!xm6p!xm59!xm7p!xm39!wg-!xkB!#6T29O3f8O2S1qQ1aQ!#6J$:O1Q1c!yd%S1rQ1eQ1fQ!#66'!z'$!sL$O2S1sO1Q1iQ1j!s>%!yi'!w<&S1tO!#6+3!ze&S1u!tm$!#6+1!sW$1Q1t!s]'s!u;-5Q1rQ1qO!#6+'qQ1uO!#6+$r!#6+2:!v-3f0!{j,;!{j2;!{jH<!{j-<!{j9;!sN'!{j;=!{j5=!{jH=!{jB<!{j<=!{j6>!{j%v!uF&v!{j@;!{j&!uj$!t8&!{j2<!{j+!sK6!{j3;O3S1w!{j6w!{j5<!{j7w!{j3<!wg-O!{j;!x=3=!x=-=!x=9<!sN'!x=;>!x=5>!x=H>!x=B=!x=<>!x=6?!x=%x!uF&x!x=@<!x=&!uj$!y5'!x=1=!x=+!sK6!x=3<O3S1y!x=6y!x=5=!x=7y!x=3=!wg-!x;:!#5#8=O3f<O2S1z!#5#+>O1Q1c!y2%S1{!#5#2!yQ$!sL$O2S1|O!#5#&!s>$!~~'!w:&S1}O!#5#3!z3&S1~!tm$!#5#1!sW$1Q1}!s]'|!u;-5Q1{Q1zO!#5#'zQ1~O!#5#${!#5#2>O!#5#5!{:3?!{:-?!{:9?Q1Cf@!{:>A!{:5A!{:HA!{:B@!{:<A!{:6B!{:$2!#Q+$Q20!{:@?!{:&@!zm%@!{:6@!{:+!sK6!{:3?O3S21!{:5!s:%!{:1@!{:621!{:3!sL$!w?%!{:;!wh'@!wL&!wh<B!wh5B!whHB!whBA!wh<B!wh6C!wh%!uZ&22!wh@@!wh&A!wC%A!wh6A!wh+!sK6!wh3@O3S23!wh63!wh5A!wh73!wh3!sL$C!zJ'!wf6!#3z8AO3f@O2S24!#3z+BO1Q1c!x[%S25!#3z2!xz$!sL$O2S26O!#3z&!s>$!#3z&!w8&S27O!#3z3!y\&S28!tm$!#3z0!sW%1Q27!s]&26!u;-5Q25Q24!ul&aQ24Q28O2!s1$5!#3z2BO!#3z5!ze'BQ1CfC!ze>E!ze5E!zeHE!zeBD!ze<E!ze6F!ze%9!ze&9!ze@C!ze&D!z@%D!ze6D!ze+!sK6!ze3CO3S2:!ze6:!ze5D!ze7:!ze3!sL$C!tC&!ze7!wH-F!wH5F!wHHF!wHBE!wH<F!wH6G!wH%;!wH&;!wH@D!wH&E!v{%E!wH6E!wH+!sK6!wH3DO3S2<!wH6<!wH5E!wH7<!wH3!sL$C!z&'!wF4!#3,8EO3fDO2S2=!#3,+FO1Q1c!x9%S2>!#3,2!xX$!sL$O2S2?O!#3,&!s>$!#3,&!w6&S2@O!#3,3!y:&S2A!tm$!#3,1!sW$1Q2@!#3,&?!u;-5Q2>Q2=O!#3,'=Q2AO!#3,$>!#3,2FO!#3,5!zE-H!zE5H!zEHI!zEBH!zE<I!zE6J!zE%B!zE&B!zE@G!zE&H!yx%H!zE6H!zE+!sK6!zE3GO3S2C!zE6C!zE5H!zE7C!zE3!sL$C!tC&!zE5!ve-J!veBI!ve<J!ve6K!ve%D!ve&D!ve@H!ve&I!v@%I!ve6I!ve+!sK6!ve3HO3S2E!ve6E!ve5I!ve7E!ve3!sL$C!yG'!vc2!~&9IO3fHO2S2F!~&,J!~&%!wT$S2G!~&3!ws$!sL$O2S2H!~&+H!~&/!w4&S2IO!~&4!xU&S2J!tm$!~&2!sW$1Q2I!~&'H!u;-5Q2GQ2FO!~&+FQ2JO!~&%G!~&3JO!~&9!yb'L!ybBL!yb<M!yb6N!yb%K!yb&K!yb@K!yb&L!y=%L!yb6L!yb+!sK6!yb3KO3S2L!yb6L!yb5L!yb7L!yb3!sL$C!tC&!yb3!v@'M!v@<N!v@6O!v@%M!v@&M!v@@L!v@&M!us%M!v@6M!v@+!sK6!v@3LO3S2N!v@6N!v@5M!v@7N!v@3!sL$C!xz'O!|zEMO3fLO2S2O!|z,N!|z%!w,$S2P!|z3!wL$!sL$O2S2Q!|z+L!|z/!w2&S2RO!|z4!x-&S2SO!|z6!sW$1Q2R!|z'Q!xS02PQ2OO!|z+OQ2SO!|z%P!|z3N!|z7!y='O!y=<Q!y=6R!y=%T!y=&T!y=@O!y=&P!xp%P!y=6P!y=+!sK6!y=3OO3S2U!y=6U!y=5P!y=7U!y=3!sL$C!tC&!y=1!v+3R!v+6S!v+%V!v+&V!v+@P!v+&!y?$!v|'!v+1Q!v++!sK6!v+3PO3S2W!v+6W!v+5Q!v+7W!v+3!sL$C!xf'O!|ACQO3fPO2S2X!|A,R!|A%!vo$S2Y!|A3!w6$!sL$O2S2Z!|A+P!|A/!w0&S2[!|A5!wp&S2\O!|A6[!|A&[!|A'ZO!|A0YQ2X!|A,XQ2\!|A&Y!|A3R!|A7!y%3T!y%6U!y%%]!y%&]!y%@S!y%&T!x\%T!y%6T!y%+!sK6!y%3SO3S2^!y%6^!y%5T!y%7^!y%3!sL$C!u`'O!y%00fT!u6&U!ti%U!u66U!u6+!sK6!u63TO3S2_!u66_!u65U!u67_!u63!sL$C!tC&!{7CUO3fTO2S2`!{7,V!{7%!uw$S2a!{73!v>$!sL$O2S2b!{7+T!{7/V!zs'c!{75!vx&S2dO!{76c!{7&c!{7'bO!{70aQ2!$'\+2`Q2d!{7&a!{73V!{77!x3$V!x3&W!wf%W!x36X!x3+!s0$IfX!x3>WO3S2e!x36e!x35X!x37e!x33!sL$C!tC&!zA1Q1NfY!tl+!s0$IfY!tl>XO3S2f!tl6f!tl5Y!tl7f!tl3!sL$C!tC&!ywAYO3fXO2S2g!yw,Z!yw%!uS$S2h!yw3!ur$!sL$O2S2i!yw+X!yw/Z!y['j!yw5!vT&S2kO!yw6j!yw&j!yw'iO!yw0hQ2g!yw,gQ2k!yw&h!yw3Z!yw;Q1Nf[!wi+!s0$If[!wi>[O3S2l!wi6l!wi5\!wi7l!wi3!sL$!sS$!uT0!tE1\O3S2m!tE6m!tE5]!tE7m!tE3!sL$!sS$!y-B]O3f\O2S2n!y-,^!y-%!u&$S2o!y-3!uI$!sL$O2S2p!y-+\!y-/^!xj'q!y-5!v'&S2r!y-7q!y-&q!y-'p!y-1oQ2n!y-,nQ2r!y-&o!y-3^!y-7!wB3^O!#k%5!sI1_O3S2s!wQ5`!wQ7s!wQ3!sL$!sS$!u<+!t59`O3S2t!t55a!t57t!t53!sL$!sS$!x^@aO3f`O2S2u!x^,b!x^%!tp$S2v!x^3!u7$!sL$O2S2w!x^+`!x^/b!xB'x!x^5!uq&S2y!x^7x!x^&x!x^'w!x^1vQ2u!x^,uQ2y!x^&v!x^3b!x^7!w29bO3S2z!w25c!w27z!w23d!w2%d!w2+!uC%!s^%Q13fcO!#zC&!s2$!#zC-!#C7'j!sL'1!s2&!uE'!se&!uz,g00UXS2{fd!sC+S2|g00VoS2}!sm'4!vd$!s5$!v=$|!sU,!z8,!#X5$<!$Du$XMS2~fef!$OF$YmS30!s?%ZMS31f!u@$e!t'%EQ!sB+jS32!sB0?!t=${ff!s:+!s1,1O2Q2}!s<'f1O1n010!s#$20000!s41!#dY5!{+9dO3fcO2S33!zk-!ub&!vx-!zE1!vt+!xb$g00[GS34Q12feO1g00\]S35!v]$33O3!yP$4!vJ+^;S36!vz%E!yJ-g00_ZS37!s@%!sp$!sD1a9S38!s^5Q1cf!z&'8!s%v:!$LK$!s$WS39O3!zz/!uL%!|c+!u:,!v/'!um/!s5'!{l-!{X%!#3/&!sr$S3:Q!v5%!sv/!v2%g00bXS3;!{|'3:!#=E-!xo%g00c8S3<Q35fc!s^&O2O1S3!#l>%3=!u-4!s$3!yu>eO3fdO2S3>!#5{+fO1Q1c!~R%S3?!#5{2!~q$!sL$O2S3@O!#5{&d!~6,!sD&O2S3A!z\5d!sB'BO2!#5{3!sW%1Q3A!s]&3@!u;-5Q3?Q3>O!#5{&3>Q3BO2!s1$?!#5{2f!v23fa!vz1!~8-5!s2&!#4n9!sq$!#4n%f!#4n-!t2+!sU&2{fg!s>+S3CQ2}!sc'!#4d&!sf$aQ3C!sP,!#4d6Q2~fhf1O2!#4>$Q!#4U&hO!#4U-Q!#4P&!s=&!#4P&i!s:+!s1,!#4P%!s<&!#4PkgO3ffO2S3D!#4P/!uN$!vZ-!xr1!wb,!xm$!#4K$hO1Q35!v?$3D!#4F0Q36!vW%!#3a/37!s;%!sa$!s?08!sT61c!t%%!~S,!sc-!|;6!tA'!t+/!s5'!u:+!y='!{_'!sr$S3E!tQ&O2!tN5;!y\'3E!~N5Q!~I%f!sT&!~I%!#l]%3F!t|4!s$3!zw3gO!zw,g!zw/gO!zw4h!s>+S3GQ2}!sc'!zw'g!zw&G!sP,!zw;i!zw6iO!zw8!s=&!zw'j!s:+!s1,!zw&!s<&!zwlhO3fgO2S3H!zw0g!zw'!uu&!zw1!vV+!zw/i!zw%gO1Q3H!zw5g!zw7!s;$!sa$!zw2g!zw7g!zw1!sc-!xi1!tA0!t+/!s5'!u:+!zw3!sr$S3I!tQ&!zw2g!zw+!s0$I!zw<g!sT&!zw%J!zw&J!t|4O!zu5!wl9iO3fhO2S3K!#:@+jO1Q1c!|z'L!#:@2!}V$!sL$O2S3MO!#:@&h!{g,!sD&O2S3N!xS5!|q&S3OO2!#:@4!sW$1Q3N!#:@&M!u;-5Q3LQ3!#uZ%1aQ3KQ3OO!#:@$L!#:@2j!v03f!#v~-j!|&'1!s2&!}t,!vi+!sU&2{fkQ13!ui'PQ2}!s2%!xj&!s5%!tS$P!sP,!}t;l!}t6lO!}t8!s=&!}t'm!s:+!s1,!}t&!s<&!}tlkO3fjO2S3Q!}t0j!}t'!uu&!xG1!w7,!}t-l!}t%jO1Q3Q!}t5j!}t7!s;$!sa$!}t2j!}t7j!}t1!sc-!{h6!tA'!t+/!s5'!u:+!y='!{4'!sr$S3R!tQ&!|`0!tN&;!v4&Q3R!}t<j!sT&!}t%S!{+%3S!t|4!s$1!zC,lQ13fk!tZ%TQ2}!s2%!zC,k!zC&T!sP,!zC;m!zC6m!zC9m!zC1n!s:+S3U!s4,!zF&!s?$fn!zFllO3fkO2S3V!zF0k!zF'k!zF7k!zF7m!zF%kO1Q3V!zF5k!zF7!s;$!sa$!zF2k!zF7k!zF1!sc-!zF9!t+4!s5'!u:+!zF3!w=&W!tQ&!zF2k!zF+!s0$W!zF<k!sT&!zF%!#sU%3X!t|4O2!u07!wj4mO3flO2S3Y!#9:+nO1Q1c!|G'Z!#9:2!|{$!sL$O2S3[O!#9:&!s>$!ud'!sD$O2S3\!xQ5!|>&S3]O2!#9:4!sW$1Q3\!#9:&[!u;-5Q3ZQ3YO!#9:'YQ3]O!#9:$Z!#9:2nO!#9:55Q3U!{S+Q!}5+!uj$!|2$oQ13!sa%!s1,!}@;p!}@6pO!}@8!s=&!}@'q!s:+!s1,!}=&!s<&!}=loO3fnO2S3^!}=0n!}='!ub$!wj3!vZ,!}=-p!}=%nO1Q3^!}=5n!}=7!s;$!sa$!}=2n!}=7n!}=1!sc-!{36!tA'!t+/!s5'!u:+Q!}=2!sr$S3_!tQ&!}=2n!}=+!s0$_!}=<n!sT&!}=%!#u[%3`!t|4!s$/!z+,o!z++pQ13fo!x`$!s1+!z+;q!z+6q!z+9q!z+1r!s:+!s1,!u}$aQ2}!s?'!z/lpO3foO2S3b!z/0o!z/'o!z/7o!z/7q!z/%oO1Q3b!z/5o!z/7!s;$!sa$!z/2o!z/7o!z/1!sc-!z/9!t+4!s5'!u:+!z/3!sr$S3c!tQ&!z/2o!z/+!s0$c!z/<o!sT&!z/%d!z/&d!t|4!u-7!wh4qO3fpO2S3e!#8D+rO1Q1c!|-'f!#8D2!|b$!sL$O2S3gO!#8D&!s>$!ub'!sD$O2S3h!xO5!{}&S3i!xT,1!#8D'!sW$1Q3!#w~&3g!u;-5Q3fQ3eO!#8D'eQ3iO!#8D$f!#8D2rO!#8D51!{N&Q3a!|i8t!|i6tO!|i8!s=&!|i'u!s:+!s1,!#7o%!s<&!|flsO3frO2S3j!|f0r!|f'!up$!w=3!v,,!|f-t!|f%rO1Q3j!|f5r!|f7!s;$!sa$!|f2r!|f7r!|f1!sc-!z^6!tA'!t+/!s5'!u:+!|f3!sr$S3k!tQ&!|f2r!|f+!s0$k!|f<r!sT&!|f%l!|f&l!t|4!u-2!yU1u!yU6u!yU9u!yU1v!s:+!s1,!yU&!s<&!yUltO3fsO2S3m!yU0s!yU's!yU7s!yU7u!yU%sO1Q3m!yU5s!yU7!s;$!sa$!yU2s!yU7s!yU1!sc-!yU9!t+4!s5'!u:+!yU3!sr$S3n!tQ&!yU2s!yU+!s0$n!yU<s!sT&!yU%!%/S%3o!t|4!u+5!wf4uO3ftO2S3p!#7;+vO1Q1c!{R'q!#7;2!|-$!sL$O2S3!|R$iQ1j!s>%!u`'!sD$O2S3s!xM5!{I&S3t!xR,1!#7;'!sW$1Q3s!#7;&r!u;-5Q3qQ3pO!#7;'pQ3tO!#7;$q!#7;2vO!#7;5!|R1w!|R6wO!|R8!s=&!|R'x!s:+!s1,!|R&!s<&!|RlwO3fvO2S3u!|R0v!|R'!u^$!w'3!us,!|R-x!|R%vO1Q3u!|R5v!|R7!s;$!sa$!|R2v!|R7v!|R1!sc-!zL6!tA'!t+/!s5'!u:+!|R3!sr$S3v!tQ&!|R2v!|R+!s0$v!|R<v!sT&!|R%w!|R&w!t|4!u+5!wf4xO3fwO2S3x!wf0w!wf'w!wf7w!wf7y!wf%wO1Q3x!wf5w!wf7!s;$!sa$!wf2w!wf7w!wf1!sc-!wf9!t+4!s5'!{y-!wf1!sr$S3y!tQ&!wf2w!wf+!s0$y!wf<w!sT&!wf%!%&f%3z!t|4!wdDyO3fxO2S3{!#58+zO1Q1c!ya'|!#582!z=$!sL$O2S3}O!#58&!s>$!u^'!sD$O2S3~!xK5!yX&S40!xP,1!#58'!sW$1Q3~!#58&}!u;-5Q3|Q3{O!#58'{Q40O!#58$|!#582zO!#585!u}9zO3fyO2!z`0y!z`'y!z`7y!z`7|!z`%!v_$!t13{O3fz!sU%!zv1z!zv7!s;$!sw$!zv2z!zv7z!zv1!sc-!xr6!tA'!t+/!s5'!sd&!zv5!sr$S41!tQ&!zv2z!zv+zO1Q41!zv<z!sT&!zv$4!te$5Q42!t|4!u&,!vw%}!vw%{!vw7|O3f{!vw7{!vw7!s;$!sw$!vw2{!vw7{!vw1!sc-!vw9!t+4!s5'!sd&!vw5!sr$S43!tQ&!vw2{!vw+{O1Q43!vw<{!sT&!vw%!%%[%44!t|4O!~mA}O3f|O2S45!~m,~O!~m$!xp&6!~m3!yL$!sL$O2S47O!~m'!s>$!u\'!sD$O2S48!|X5!xg&S49!tm$!~m1!sW%1Q48!s]&47!u;-5Q46Q45O!~m'45Q49O!~m$46!~m3~O!~m5!yt$p+01@!yw%}!yw7~O3f}!yw7~!yw7!s;$!sz$A!yz4~!yz7~!yz1!sf1!y}9!t27!s8-!sm&!z'4!s{+S4:!t]&!z-2~!z-+~O1Q4:!z-<~!sT&!z-%!%%V%4;!u07!u4%!vX0!w8'!v[3!s>+!sl$B!v^3!s]91c!x/+!vd+!so5!vg8!t>;!s8-!ss,!vm8!%4x$4<!tl,!vp1!ti+;Q1j!s3'4<!vv;!sH$!s],!v|%!$;B%4=!uE7!~,?!sS%!u6$AO2S4!$;=+p+01CO1!t8&!y&&!$;C2!sA&!sU,O2S4!$;I'!sD+!v+-!sJ&!t;$B!~H4!t9+O2S4C!u3$!~K2B!~K&B!~K'!$;U04?Q4!$;U+4>Q4C!~K&!$;U2!t[+!s$/f0!xj3A!zB:!ul1!zB4A!zB:A!zB4!v]2O!zB:B!tV:B!se+D!tV7B!tV:B!tV4!so1!yOHD!yO%CO2S4D!yO0E!yO+!x^&E!yO6C!t@+E!sK%F!yO/C!yO2!%3X%S4G!yL8!v[&S4!$~[$!yL2G!yL&!$~P&4FO!yL0EQ4D!yL,DQ4H!yL&E!yL6!%523S4I!#Df'!wt%D!wt:E!ui+G!wt7E!wt:E!wt4!so1!yJ5!t<$F!sK+H!t<7F!t<:F!t<4!so1!y0FH!y0%GO2S4J!y00I!y0+!u/$S4K!y06G!t>+I!sK%L!y0/G!y02!%-\%S4M!y08!v?&S4N!y07M!y0&M!y0'L!y01KQ4J!y0,JQ4N!y0&K!y06!%063S4O!y0,7!v_&!sS&J!wZ7I!wZ:I!wZ4I!so+K!wZ5!ss%J!ss:J!ss4J!ss+!$~]%!xMAL!xM%KO2S4P!xM0M!xM+!td$S4Q!xM6K!t<+M!sK%R!xM/K!xM2!%&,%S4S!xM8!ut&S4T!xM7S!xM&S!xM'R!xM1QQ4P!xM,PQ4T!xM&Q!xM6M!xM5U!xM,8!v]&!w98M!w94M!u{+O!w94!sY$N!sY4N!sY+PO1!wjCP!wj%OO2S4V!wj0Q!wj+!tH$S4W!wj6O!t:+Q!sK%X!wj/O!wj2!$}T%S4Y!wj8!uX&S4Z!wj7Y!wj&!${V&4X!wj1WQ4V!wj,VQ4Z!wj&W!wj6Q!wj5[!#U'+c!v[&!vw2Q!uc+SO!$^Q$dS!v|AS!v|%RO2S4\!v|0T!v|+!%#W$4]!v|6R!t?+!$x2$4^!v|/R!v|2!sJ&_O2S4`!w#8!%$L&4a!w#7`!w#&`!w#'^!w#1]Q4\!w#,\Q4a!w#&]!w#6T!w#3g00e2S4b!sO$!t\,S4cQ11Q1EQ1BO2S4d!t\&!sI%!w-$!sF'@!sa,!t+&!#fW'000S4e!sa'!so$fg00eZS4gg00f6S4h!sd,UO1f1O3pB0000i222HapB0122S4iQ4fQ4g!sp'@!s[0O2S4j!%%f/2S4kQ!uJ&;O2S4lQ!u8,;!u1,[!tz3m!t6&!te&;!t^,!tX'n!tX1!sh+S4o!tI'p!tI']O2S4q!tI-]!tI,^!tI3r!tI1]!tI5s!tI1^!ui3t!tF'!yq-!$wq&4u!tU-!sF-Y!v]%v!x=3!sI-!$y>$4wO2S4x!u+3y!u+1!s]-[!s]%z!u>5{!x;64zO2S4|!uI3}!uI'!z{$!$u/$4~!uA-!s>$]!zM5!s>$^!zM650!u$1!sO$_!z8/!tu&51!z27!sU'O2S5!%0r02S53p-!#pq$=g00fZS54g00g:S5!&5W$gfS56Q!s3&hFS57Q1=Q!s+-g00hdS58Q1=f2O2S59f2g00iBS5:Q1=O1O4f2Q!s2,1!s2,g00i`S5;!s5$g00j>S5<g00jbS5=!s;'kMS5>g00klS5?Q5?g00lLS5@g00llS5AQ!sQ&Q5>Q!sG$Q!sB$mPS5B!tm%n;S5C!uY$7O2S5Dg00n^S5EQ!s<&A!s%'7O1O1S5FO1S5GO2S5H!tr$oES5IO7g00oeS5JQ5?O1Q5<!tG7Q!t^9Q!tY$Q5Hg010GS5KQ5DO4Q5IO7Q!sw&g010nS5L!se7f4O6S5MO8O8g011R!sJ,@O2S5Ng0124S5Of0f2g012fS5PQ30g013@S5QO2S5RQ1<!s9&`f0f2O2Q5QO3dg014L!u|$Ef1O3S5SO4S5Ti234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zD$6i274__x2!s4$7i284__p!sB%8!z'+Q11f0f!zQ$UQ15!&Cn$f4!{]/!z`$6!s+$7!s+$8f0g014k!}c&]!#:p'_!#;h$Zf;O5i297__arith!tk$9i2:6__sat1!s6$:i2;!s6%2!s6$;i2<!s6%3!s6$<i2=!s6%4!s6$=i2>!s6%5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A!s6%8!s6$Ai2B!s6%9!s6$Bi2C7!t^%0!s7$CO2i2D3Hlr!vA$Di2E4Hlow!s4$Ef1f0O2n21!#y~$1012!s/$00i2F1H!sK$Fi2G3Hnx!s3$G!sX'01!sX3!sS'H2Hc!s2$H!sREI2Hd!s2$I!sRCf0O1!#J,,!#Wq+!wi$C!#]]3CO!#]]&!%oM+5Q4A!#Wu+O!#Ew3A!#]K-AO1Q4A!#]K>A!#\9-O1S5!#C[%5V!td-!#?>,!u53!#X86!s8-!u5&BO!#_l8!%a~$5W!#Xf+!uG5B!uG/BO1Q5W!uG?B!s],!uG%!$NV%5X!tB/!uE+!#U{8!sO$F!uG4G!uG+E!uG:!#SE$5Y!#V9+!uG5E!uG/EO1Q5Y!uG?E!s],!uG%Z!uG&Z!tB/!wf0!t~'H!t~+F!t~:!%[C$5[!#V{+!t~5F!t~/FO1Q5[!t~?F!s],!t~%!#FD%5\!tB/!wE'O!$>Q$!s@%J!t~+H!t~:!#Qv$5]!#TG+!t~5I!t~/IO1Q5]!t~?I!s],!t~%^!t~&^!tB/!v|-!t`1!%U%$5_!#U4+!t`5J!t`/JO1Q5_!t`?J!s],!t`%!$LB%5`!tB/!v^%U!%5Z%!t`-N!tQ$!#RX'!t]5M!t]/M!#LE1!#O|%!tl=M!sl,!tl%a!tl&a!sh2!tF4N!tF/N!tF2P!tFCN!sl,!tF%b!tF&b!sh1Q!#Pi8!tF'P!tF2R!tFCQ!sl&Q!tF'c!tF&c!sh&S!sh%g015HS5d!s<&TO1Q4cQ4eQ4iQ4kQ4lQ4mQ4nQ4pQ4qQ4rQ4sQ4tQ4uQ4yQ4{Q4}Q4~Q50Q51Q!#EI'54Q55O1Q!#E7%Q!#Ds$!z0$eQ!#DE%!#BG9g016`S5f!#BcSg017DS5g!v_$!v+%O2S5hQ!#Bs-S5iQ!#Bi93O6S5jO7S5k!#CA&!#C{A!t9%EO2S5l!t42mO8Q5NQ5T!#BF$!#B:$!#B1$!#B%$!#Ak$S5n!#An&4Q1!%wd$5o!x>$E!s3%p!#Ah38S5q!|L&!wx$_O!%&7$!s5,p+01WO!tC%!#@%$:!#AG$!#A=$!#A3$!#A%$!#@w$!#@m$!#@c$!#@Y$!#@N&!#L5%4_O2Q5d!#Vr+S!#9e'!#RP$5rQ!#Tc-!#T@$!#TU1TO!#M-+!#S$/00!#Lt1!sU$V!#Lt4!#S};!%Q4$5s!#Lq0!z{=!ty$4v!tr/4w!tk,|!tk?!#Pc,!#Oh$5t!tvF5tO2S5u!to3!#P],]!vR2!s;$^!vR-52!te?!sU$`!vRI!sR'O2S5v!ta2!#I:$!}w4!#O}$9!#OK-S5w!~&B!|NB!#Nc'!}a&xQ5E!#MV4!skBlQ5Kg017gS5y!s7$DQ5xO3S5z!sn&O8S5{!}CF7S5|Q!#L0'!&d'$5}!vW'?f1f2O!#Sj0!#L0%S5~f0!vs,!y2&^!}>%[!}>p!yb&r!#7_%8JS6!%i?'!#a#&T!#8x1!|&%6!s'$2O2S63Q11Q6!#a0-!}U'!sX14O2S65O2S66g018e!t--61!~M0!#b2$67!~P3U!z|/s!#XI168!~S6W!#XI569!~V<W!tG%:!#XI16;!~YCwO2S6<!~\-z!tw,u!tw3=!~_<!}j$S6>!u&5?!u&66>O2S6@!t{3A!#^g,!#3]&!~]/O2S6B!#^n0!tK'!#8B+O2S6!y>3!sP+^!sP+!~S%6DO!#\w26E!u[43!t%&!sa&a!sa%F!ub5G!ub7FO2S6H!ub3I!#5I/!t\&J!#5L2a!yN-!{1/!%Ob$6K!u23L!#5a5c!y`7M!#5d;!%L=$6N!u#3O!#@`:!#@VBQ!#@Q:mQ5j!#54-!#>iI!#>f,Jf1O2Q!#>Y6!#K\%j!vc&!|:0!vs$O2!sD,ff!#4Jfi2J!#XC%!#Y|$Ji2K!s7&!#Y}$KQ67Q68Q69Q!}N>6<Q6=Q6?Q!{u,!#;G,!y62_!#3^-v!#;\Ca!#;\M!{L&P!#=?76D!tZ/6F!|~;`!|C+!zp&QO2S6R!#?<A!wl'!zP1S!u1F6SO2S6T!#=`4!ztV!#<[B!#=8,S6U!{,+6U!{,C!#<G$!&xV%!s0&!&-^06f0Q6Nf>O2!zUe!zJ%!z?%S6VO4g019F!#:a065Q6Vg01:2S6W!tm$!x5%a!#;N+Q!#;L$XO2!u5'!sg$U!&;n$i2L1z!uT$L!{KT6BQ6EQ6GQ6IQ6JQ6LQ6MQ6O!#B^:!#BI,!wh@Dg01:NS6Yg01;5S6Z!s<$xQ5zO3!#B7'!#ABD!#A?&<Q1=f0Q1af1Q1?!#fV%6[O2O3!#A9-!#A6'c!#A6'!|W$!x6q!#R|&!#@='6XO3Q!x%&!#?W&!wn0V!#5Z&f0!#;8$!wq$!#@I-!#L,$6\!#@I2V!#3i,!#?F/000S6]!#@I5X!#9g6^!#@I;!#ua%!#9d0_!#@FBzO2S6`!t{,5t!tt,@!tt3a!#@F;!%jS$6b!u#5c!#3e6b!tx5d!#5i&C!#5i/D!t],H!#5E=6Q!#5+?!#6%/!#M>2a!#8`6b!wu/N!#8`Cd!#8`Md!wo5!#oR+!}^?!#>UPM!~7CQ5EQ5x!#6y'e!#?&,6e!#?&G7!#?00=Q14f2Q5U!vX$!#LN$S6f!#77-!~<%!#?B+!v;%j!w8-!{8-!#;2%g!sG,fgO4!~as!#7C&WO1!#;|+U!#;|'!#J0%hO2f0O!#q~$FQ1e!#8=$O2g01;XS6i!xM,!#83$!#7ek5nQ!#Z=0!%k>&!s5,p!#O}j!v70!u7l|Q!#R-,!#7v/p+01^!u/sO5O6O5O4Q14Q63Q66!wk$<;S6j!za$!$ch+!xW&O!#<s,O!$4-6!&-i%S6k!#=L%!#:c'!$5o+XO!$5o&!#RK%l!$5o5V!yl+!&$&$6mO1S6n!#Sq+!#9U'!sM/O2S6oO2S6p!tj6!&//&6qO2S6rO2S6sO3!#?%&!uh$!#fq'U!t+2!{A&t!uL-!v=3V!v=-!#:`$6qO2!up3f0O2Q6r!#=[$012Lg01<Y!|f/!|c,!tX+6\Q6]Q6^Q!#:C=6`Q6aQ6cQ!#8m'!sz%!#QV%u!#7\2`!#7\-P!#:]2v!#7_5b!#<S6w!#930K!#:J2x!#:J&FO2S6y!#:M,Q!tM,T!tM3z!#Ho8b!y'+!%kJ$6{!t_5|!#<36{!#<34}!#Pk\!#hr,i!#POO!#h,%!#j?$!#HO2!#88/!u['!#4m-d!~d%\!#4mt!yuR6uQ6vQ6wQ6xQ6yQ6zQ6|Q6}!#=,[6e!#<<S!t:'UQ!#;{6f0!yG7!{t%!v[~!v[_!#X9sj!#@bDK!#pU&;O2S6~!#@m&70O7S71!wZ+70!#XtQf1!'K=$72Q15f!{&%!{P<!#v:%!#@U,!s2,fk!{R~!{R~!{R>!#]0<6eO7S73!w=,3!{qP14Q1J!#E#%4Q5pQ6f!w<67f0Q!#DT1!#?:r7!#=s%UO1f4O6!$ML7V!$ML$UO2S74fJO6!#<A%74!#;v/W!#>h'!#?V%!#<`&6hO!$M=,UO1Q6tO2O2Q6!&>f&6!$}V:!s~%!#=H%2S75Q6s!$M>16o!#:9$6!&8]&6m!s|$2S76!sL&6lQ7!$sR+75!#>&'6l!#?`0!#@&-!sk'7O2f0Q60Q76Q77f1g01>3Q6n!tG&!tR%pO2g01?J!#AL/W!#4~'!&C7$1S78!u~,W!#@C1!&C[%S79!#<Y%fQ78Q!s4%@Q1Bg01@]S7:Q7!'>n%Q!#Z%-7:!tI0X!tI+!$I<$7;O1S7<O1S7=O2S7>!s`$1!#CN2Y!s]+!$I<$7?!x$/Y!u$2[!vG'f0!#V0&f0!t^';O2S7@g01A=Q7;g01BU!uL'<!sy,X!sy2!&C`'S7AQ7>!v$%7A!ux+C<S7BQ1E!t-&CO2S7DO2S7Eg01CY!|l'1Q1=f0i2M1!$=g$M!s9%!$%2$D>Q5}O1i2N1y!sD$N!sJ&7AQ7AQ5P!{B$AO2Q7>Q7Dg01D\!t#'!s%/@!t3$!t-'!s19@!sS&!s{$g01EB!tU+EeQ1@!#v<$O4O2i2O1m!s]$Oi2P1n!s1$P!v8$B!tb&1BO2S7FQ7=Q7Cg01FIS7Gg01FnS7H!tg,7:!x|$!t_87H!uV':f0O1!w}&MQ7<Q7CQ7G!sA$!sr+g!sa0:!sC$B!#bv%!s<%g01GMQ7;Q7;!t#';O2O<O<OBO<f0O4Q!wa$H:!w{$?O!$y#'1!s7,<!t#+!s7$S7IQ7?O3O!$6L&7?Q1E!sO,IQ1E!&=4%!s[%!z}+Z!z}+!$#V$7JO2Q1=!#]]/!{?&K!#]]2\O!#pX3!s>$!#tg$7L!#Fs17M!#]o5^!#HB57N!#]o;!$Q]2!sU$O!#]oA!#M:-!#kI$7PO2S7Q!#uN0;!#=:-S7RO!#kG4!sI'!#j]$7SO2S7!#IR27U!#^X;!#IK$7V!uh5W!uh67V!ua5X!uI%f8!#]<,f9!tx1f:O!$'S=f;!#]3Df!&^S2!#^c0!&+X$7Y!#N02hO!#vX8i!w{2!vD$Z!#N?5j!x{7[!#^{;j!x{7\!#{72g!{H+!&$w$7]!#`p/!sM'h!sM+!s}&!xk43!sj&!sM&!%r$'!w0;!s[,j!s[+!%n3$7^!#aWE7^O2S7_!wN21!#BuC!$,e$Of0f2Q5RQ5S!#^e%!#B><!#Z1,l!#F$'j!#?0$!#Au0!#AiYi2Q!#w\%!ss%Qi2R!s7&!t^%Ri2S!s7&!$RM$Si2T!s7&!#_N$Ti2U2z!#lb$Ui2V2H!s2%Vi2W3H!s?&WO2O6!#;E%7@!$8d$4v!#4z/YO1!$8K4Z!#4w9[!zw5!#4q5\!$8ZM!#6c%`!|l3!#4nK_!z[&!#4h7!$%%$7a!uC27P!u<@7R!zLGRO2S7b!~t>cO!#jY5d!~q:e!vxC!sL$f!#jhM!&An$7c!tp9?!#7_+!tP1S7d!~k6d!sM+!s}&e!~n;e!sP+!#5l%f!#5A4g!~t9f!sa+!&4=$7h!#5S4!$l;67hO2S7!$l427k!#Sh[!#Ri,!$:mDQ!$:h$6~Q5DO3S7l!$:h'!$E&G7m!tu&72!{#/f!uw$n!uJ0!$E$&7o!#SP6!&AY%!s2'fo!#4W/!#OH_!s+$Q!x`24vO!#J_21aQ7J!$7U$7pO!#g50@!}o-!xR$!&bE%S7qO!#ei&!#4F-!#K:%r!#4I2[!|O-!#3=/!yp$s!#4=5]!#<36t!y^0!#By/!sF$u!#41A7aO2S7v!tl,7P!te,b!te3w!#3f0!$,<3S7x!t^1!$,41S7y!#3a/!#An%z!#3d2e!v;/c!tT3{!#3X5g!v;7|!#3[;gO!#?H5!$pw&7eO2S7!$pp,7f!t\,!$Ja1S8!#6r1!$tb48!$pS67]!tN48!#>CF!}}?!$'=%zQ7lO3Q6Y!~0-x!$'N[Q1aQ6[!~'&0!|9$7nO!$'N8i!}{+!v~$!}m-Ti2X!#>5%!$iM$Xi2Y!s7&!$iN$Yi2Z!s7&!sY%Zi2[!s7%2!$iO$[i2\!s7&!$8C$\i2]!s7&!t:%]i2^!s7&!uR%^i2_!s7&!u]%_i2`!s7&!#?v$`i2a!s7&!#?v$ai2b!s7&!tx%b!#N&&p!~U0!#>/$83O3Q7F!vI'BQ1BO3S84Q84!v]-CQ6>O2!se0!#>,$3g01H\!#Rb$I:S85!#U0$IYS86g01J8S87!vp&!$B+1Q87!$&w1O2S88O2S89Q89Q!sq$!sK'!s],S8:O2g01JWS8;!xU%!x2$N!xa'!s5&f0Q86Q!tK+!$Bn1!tK0!#@G%O1i2c1f!yW$c!tM%O1S8<Q8<!#Ta&!t9'8<O2O6Q!tO'Q8<Q88Q8:f0O6O6i2d2H!|J%!$m@$Ff0O!x_%!s0-Q1e!|X'JO2Q4xO2S8=Q!#}:$7JQ4wQ7rQ7sQ7tQ!#5[=7vQ7wQ7xQ7yQ7zQ7{Q7|Q7}Q7~Q80Q81Q82!#zz1!{J0p+01d!#:>/!|h%X!{9%!{-%!z{%!zp%!ze%!zZ%!zO%!zD%!z9%!z-&!u/k7mQ!#<Q8g!#<Q,g!&-w$!u9qO5!#dG'8!#<C&83!#ce'5!#dW+]O!#dW&!#W3$8>!#c~7\!#c~$[O2S8?O!#cD&8?Q4|O2!s1$>Q7q!#4L$KQ7MQ7NQ!#V==7QQ7UQ7WQ7XQ7dQ7gQ7iQ7kQ7YQ7ZQ7[Q!#P|/;!xi,!|u%@!#Ht3!sF$!#Pn:!sF'!#Pg7S8A!#Dt3!sW'!#Pc$8B!#9I4C!#9I58BO2S8D!#9L2E!~9+!s%+g01K4S8FQ55g01KTS8Gg01L@S8H!sD%LiS8I!s1%MRS8J!s]$VO2S8KQ!sJ$Q!sE$Q!s@&UO2S8L!s4'TO2S8MO3Q8MO3O3!sQ'!s`&g01N;S8N!s1&d!s-%OE!$Z-&8O!sn'SO2S8PO3!s6'RO2S8QO3O3O3g01OcS8RO2!#;t&O3!$[}2!s+%!$[~$f2!s6'8Q1=f4O2f6!$\B+!%+u$!%,`2!sR&5O2S8Sf6!s5&6O2S8TO4!sf/f3!sr/!#pWC!$G&Y!#uK'!xV$U!#uK&8VQ!%+s@g01PO!s?7O5S8W!$^/PQ3!x:$Ug01QV!&px$!#??&O8O8S8XQ!%-P_!$Ia$!$`1$8Q5!$xp$8Y!$`'3!va]!t&'!%0r%!+Gz'8ZO1S8!#43%\!t?hxQ6Y!#Bs&Dg01R4S8]!v^$\Q8Y!{/$!t5g!uH+!|O&^Q!%3R/8!%3R,8!$/z$8`!tGK!$owTQ!$ob$!t1-!sS?8`Q5KQ!#}X'!t`~Q8^!t`I^!t`<!$#|Ex!{s-!s$,!#HBFi2e4__x!#PQ$ei2f4__x4!s4$fi2g4__x!sV%gi2h4__x!s^%hQ!#8+3Q4fQ4o!#9T&a!#:,$f!#xB&Ef7O!'e<&4Q1af3Q1ef8f!%mH$3Q11f6!sI%!$x0-f8!se$f8!&ud%S8bQ8bQ15f7f8!#:o0!s+D!$Ch0e!s+$f!s+$g!s+$hf0!#w2%7!%J2/jO!#uv0!&\m'S8c!#<\03!#<|,S8d!s7,!s`,!#?L7k!#?L$jO2S8e!#@2+l!#@2'!&d{$8ff;f@fCfDp+01gfsp+01dO=!#Azpi2i!#KN%!#M7$ii2j!s7&!t2%j!#@yk8@Q8AQ8CQ!#>k6!s%&8FQ55Q8G!#>>-g01R!#Y,$6!%@E,!s%=5GO1!s$<2S8g!#>j&!t1%!#>5$XO2Q8N!s7$OQ8K!#?9$L!s,%!#?q4WO2S8h!s@'!#@<'MQ!#>x$S8i!s^3hQ!#?K$!s4%!tQ+PQ8i!#?R$!t9%!#?QE!#?]58!#>t%7O2O4f4Q8T!%EU$!sQ>8!sQ$8!#@+78S!#?Qg!#>qCQ!#>VO!#9c%5FO2S8j!#5X,!#7sC!#>a[!#A5'!#>Qf!$wh$!u:$8[O2S8k!s4'_O2S8l!#=>5!#@SKAQ!#?:&m!#C7'n!v:G!#B$a!#?O%mQ5x!#[R$!w_+!#?SfAQ18Q8Z!}n'o!wY$m!t/hD!#Ak+8^!u='o!#]X$!#AfJ8n!vZa!yy%k!#A[~!#A[$k!#?yHk!#A[~!#A[0l!t`Il!#A[W!#G2&!zS%5K!xV-j!#Jf/!s$3!$\UKe!#Ag$!#A_$!#AW$i2k4__x!sF%ki2l4__x8!s4$lQ!#;4:!#Sd,f5!#@n0!#UR-f7f6!#UI+f9!sP28a!$S7'f9!#Q'$!#B@$;f:!#Bc'5Q1af7Q1ef<!ss%!sI$Q1Ef<!t#$f;!s/%!#Bm/!&$|$f=!#Bm'pQ8p!#Xd$f:f;O2Q1af<f=!#Vl2!s+V!#C5C!s+$k!s+$lf0Q8cQ7_!#BQ78DQ8fQ8dQ8ef1f6f;f?fAfDfF!#A}/!#qn$!#A}k!s+$i!s+$jO4i2m4Hpow!s6$mi2n4Hp!$$$%ni2o3Hz!#b>$o!s+%i2p3Hz!#hM$pO4O4i2q6Hspl!%Vh%qi2r2H!t2%ri2s3HpL!s3$si2t3HpR!s3$ti2u3Hlb!z2$u!s+$!%SN'0!%SN3!sF$F!s+$G!sLCi2v2_!%S{$v!%RnB!s+$!%S<Gn21!sD'2!s/$!s'$i2w6Hphas!|r%wi2x4Hcov!s4$x!%ThDy4Hpos!s4$y!%VD'!sT<z4Hcnt!s4$z!sTE{5HwinU!s5${!tYE|!sU$L!s5$|!sUE}5Hhuf!#3[$}!sUE~4Hle!$?Z$~!sT=i307HrootmxpB0130i315Hc!v}&31!uk+!xi;326Hupper!sV$2!tfD335Hwork!sU$3!sUE45Hcnt!s5$34!sUE55Hlen!xN$35!sUE66Hcode!sV%6!sVE73Hn!vr$37!sSE84Hmxz!sT$8!sTE95Hmxn!sU%9!sUE:3H!wy&:!sSE;5Hmas!w:%;!sUE<5!y%$!sU$<!yR?=3Hrl!sM$=i3>4Hin!}>$3>i3?4Hct!to%?i3@2s!su%@i3A4!x?+Ai3B1c!s1$Bo").
Qed.

(** (a) the fill never writes below next *)
Lemma after_fill_a : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> SubSt c cnt0 st ->
  forall j, j < s_next st -> FILL c st j = s_tbl st j.
Proof.
  intros c cnt0 st Hctx Hinv Hsub j Hj.
  pose proof Hctx as Hctx2. pose proof Hinv as Hinv2. sub_intro Hctx Hinv.
  destruct (Z.le_gt_cases (s_len st) (x_root c)) as [Hle|Hgt].
  - rewrite (fill_phase1 c cnt0 st Hctx2 Hinv2 Hle).
    destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & Hrl & _)]; [| exfalso; lia].
    apply fill_miss_below; [apply pow2_pos_z; lia | lia].
  - rewrite (fill_phase2 c cnt0 st Hctx2 Hinv2 Hsub Hgt).
    apply fill_miss_below; [apply pow2_pos_z; lia |].
    assert (0 <= s_huff st / 2 ^ x_root c) by (apply Z.div_pos; [lia | apply pow2_pos_z; lia]). lia.
Qed.

(** (b) units done BEFORE the fill keep their pointer status *)
Lemma after_fill_b : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> SubSt c cnt0 st ->
  DonePtrs (x_root c) (s_next st) (FILL c st) (Pos (it_mass 15%nat 1 cnt0) st).
Proof.
  intros c cnt0 st Hctx Hinv Hsub i Hi Hu.
  pose proof Hctx as Hctx2. pose proof Hinv as Hinv2.
  pose proof (after_fill_a c cnt0 st Hctx Hinv Hsub) as Ha.
  destruct Hsub as (Hdone & _ & _). pose proof (Hdone i Hi Hu) as Hp.
  sub_intro Hctx Hinv.
  destruct (Z.le_gt_cases (s_len st) (x_root c)) as [Hle|Hgt].
  - (* phase 1: the done index is outside huff's class *)
    destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & Hrl & _)]; [| exfalso; lia].
    assert (Hne : i mod 2 ^ s_len st <> s_huff st).
    { intro E.
      destruct (class_window_z (x_root c) (s_len st) (s_huff st) i ltac:(lia) ltac:(lia) Hhuff Hi E)
        as [Hnd _].
      apply Hnd. rewrite <- Hpos. exact Hu. }
    apply (ptrok_ext (x_root c) (s_next st) (s_next st) (s_tbl st) (FILL c st) i); [lia | | | exact Hp].
    + rewrite (fill_phase1 c cnt0 st Hctx2 Hinv2 Hle). symmetry. apply fill_class_miss; [lia | exact Hhuff | exact Hne].
    + intros j Hj. rewrite Hnx in Hj. pose proof (pow2_pos_z (x_root c) ltac:(lia)). lia.
  - apply (ptrok_ext (x_root c) (s_next st) (s_next st) (s_tbl st) (FILL c st) i); [lia | | | exact Hp].
    + destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & Hrl & Hnx & Hlow & Hlb)]; [exfalso; lia|].
      symmetry. apply Ha. lia.
    + intros j Hj. symmetry. apply Ha. lia.
Qed.

(** (c) phase 1: a unit completed by the fill carries the leaf just written *)
Lemma after_fill_c : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> CtxLeafOk c ->
  s_len st <= x_root c ->
  forall i, 0 <= i < 2 ^ x_root c ->
    UnitDone (x_root c) i (Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st)) ->
    ~ UnitDone (x_root c) i (Pos (it_mass 15%nat 1 cnt0) st) -> LeafOp (FILL c st i).
Proof.
  intros c cnt0 st Hctx Hinv Hleaf Hle i Hi Hu1 Hu0.
  pose proof Hctx as Hctx2. pose proof Hinv as Hinv2. sub_intro Hctx Hinv.
  rewrite (fill_phase1 c cnt0 st Hctx2 Hinv2 Hle).
  assert (Hcls : i mod 2 ^ s_len st = s_huff st).
  { apply (unit_cross_short_z (x_root c) (s_len st) (s_huff st) i); try lia; try exact Hhuff; try exact Hi.
    - unfold UnitDone in Hu0. rewrite Hpos in Hu0. lia.
    - unfold UnitDone in Hu1. rewrite Hpos in Hu1. lia. }
  rewrite fill_class_hit by (try lia; try exact Hhuff; try exact Hi; exact Hcls).
  apply it_here_leaf. exact Hleaf.
Qed.

(** (d) phase 2: the current sub-table's class/coverage clauses advance by one code *)
Lemma after_fill_d : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> SubSt c cnt0 st ->
  x_root c < s_len st ->
  ClassDone (s_curr st) (view (FILL c st) (s_next st))
    ((Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st) - ustart (x_root c) (s_low st)) * 2 ^ x_root c)
  /\ CovBelow (s_curr st) (view (FILL c st) (s_next st))
    ((Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st) - ustart (x_root c) (s_low st)) * 2 ^ x_root c).
Proof.
  intros c cnt0 st Hctx Hinv Hsub Hrl.
  pose proof Hctx as Hctx2. pose proof Hinv as Hinv2.
  pose proof (sub_len_le_curr c cnt0 st Hctx Hinv Hsub Hrl) as Hlc.
  pose proof (fill_phase2 c cnt0 st Hctx Hinv Hsub Hrl) as HF.
  destruct (sub_pos_facts c cnt0 st Hctx Hinv Hrl) as (Hsplit & Hb & Hlo & Hhi).
  destruct Hsub as (Hdone & Hused & [(Hlr & _) | (_ & Hop & Hval & Hc1 & Hcm & Hcd & Hcb & Hsz & Hub)]);
    [exfalso; lia|].
  sub_intro Hctx Hinv.
  destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & _ & Hnx & Hlow & Hlb)]; [exfalso; lia|].
  assert (Hbits : c_bits (it_here c st) = s_len st - x_root c)
    by (rewrite bits_here_val by lia; lia).
  assert (Hpow : 2 ^ (15 - s_len st) * 2 ^ x_root c = 2 ^ (15 - (s_len st - x_root c)))
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (HQ : (Pos (it_mass 15%nat 1 cnt0) st - ustart (x_root c) (s_low st)) * 2 ^ x_root c
               = zrev (Z.to_nat (s_len st - x_root c)) (s_huff st / 2 ^ x_root c)
                 * 2 ^ (15 - (s_len st - x_root c))).
  { rewrite Hsplit. rewrite <- Hpow. ring. }
  assert (HQ1 : (Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st) - ustart (x_root c) (s_low st))
                * 2 ^ x_root c
                = (Pos (it_mass 15%nat 1 cnt0) st - ustart (x_root c) (s_low st)) * 2 ^ x_root c
                  + 2 ^ (15 - (s_len st - x_root c))).
  { rewrite <- Hpow. ring. }
  rewrite HQ1.
  split.
  - pose proof (classdone_fill_short (s_curr st) (s_len st - x_root c) (s_huff st / 2 ^ x_root c)
                  (view (s_tbl st) (s_next st)) (it_here c st)
                  ((Pos (it_mass 15%nat 1 cnt0) st - ustart (x_root c) (s_low st)) * 2 ^ x_root c)
                  ltac:(lia) ltac:(lia) Hb Hbits HQ Hcd) as Hcd'.
    eapply classdone_ext; [| exact Hcd'].
    intros j. rewrite HF. symmetry. apply view_fill.
  - rewrite HQ in Hcb.
    pose proof (cov_step_short (s_curr st) (s_len st - x_root c) (s_huff st / 2 ^ x_root c)
                  (view (s_tbl st) (s_next st)) (it_here c st)
                  ltac:(lia) ltac:(lia) Hb ltac:(lia) Hcb) as Hcb'.
    rewrite <- Z.pow_sub_r in Hcb' by lia.
    rewrite <- HQ in Hcb'.
    eapply covbelow_ext; [| exact Hcb'].
    intros j. rewrite HF. symmetry. apply view_fill.
Qed.

(** (e) phase 2: a unit completed by the fill is the current one, completed exactly *)
Lemma after_fill_e : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st ->
  x_root c < s_len st ->
  forall i, 0 <= i < 2 ^ x_root c ->
    UnitDone (x_root c) i (Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st)) ->
    ~ UnitDone (x_root c) i (Pos (it_mass 15%nat 1 cnt0) st) ->
    i = s_low st
    /\ Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st)
       = ustart (x_root c) (s_low st) + 2 ^ (15 - x_root c).
Proof.
  intros c cnt0 st Hctx Hinv Hrl i Hi Hu1 Hu0.
  destruct (sub_pos_facts c cnt0 st Hctx Hinv Hrl) as (Hsplit & Hb & Hlo & Hhi).
  sub_intro Hctx Hinv.
  destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & _ & Hnx & Hlow & Hlb)]; [exfalso; lia|].
  assert (Hil : i = s_low st).
  { rewrite Hlow.
    apply (unit_cross_long_z (x_root c) (s_len st) (s_huff st) i); try lia; try exact Hhuff; try exact Hi.
    - unfold UnitDone in Hu0. rewrite Hpos in Hu0. lia.
    - unfold UnitDone in Hu1. rewrite Hpos in Hu1. lia. }
  split; [exact Hil|].
  unfold UnitDone in Hu1. rewrite Hil in Hu1. unfold ustart in *. lia.
Qed.

(** the pointer of a sub-table that the fill has just completed *)
Lemma sub_completed_ptr : forall c cnt0 st, CovCtxOk c cnt0 -> CovInv c cnt0 st -> SubSt c cnt0 st ->
  x_root c < s_len st ->
  Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st) = ustart (x_root c) (s_low st) + 2 ^ (15 - x_root c) ->
  PtrOk (x_root c) (s_next st + 2 ^ s_curr st) (FILL c st) (s_low st).
Proof.
  intros c cnt0 st Hctx Hinv Hsub Hrl Hfull.
  pose proof (after_fill_a c cnt0 st Hctx Hinv Hsub) as Ha.
  destruct (after_fill_d c cnt0 st Hctx Hinv Hsub Hrl) as [Hcd Hcb].
  destruct Hsub as (Hdone & Hused & [(Hlr & _) | (_ & Hop & Hval & Hc1 & Hcm & Hcd0 & Hcb0 & Hsz & Hub)]);
    [exfalso; lia|].
  sub_intro Hctx Hinv.
  destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & _ & Hnx & Hlow & Hlb)]; [exfalso; lia|].
  assert (Hlowr : 0 <= s_low st < 2 ^ x_root c) by (rewrite Hlow; apply Z.mod_pos_bound, pow2_pos_z; lia).
  assert (Hkeep : FILL c st (s_low st) = s_tbl st (s_low st)) by (apply Ha; lia).
  assert (H15 : (Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st) - ustart (x_root c) (s_low st))
                * 2 ^ x_root c = 2 ^ 15).
  { rewrite Hfull. replace (ustart (x_root c) (s_low st) + 2 ^ (15 - x_root c) - ustart (x_root c) (s_low st))
      with (2 ^ (15 - x_root c)) by ring.
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  rewrite H15 in Hcd, Hcb.
  assert (Hposv : forall j, 0 <= j < 2 ^ s_curr st -> 1 <= c_bits (view (FILL c st) (s_next st) j)).
  { intros j Hj. pose proof (Hcb j Hj (unit_done_at_full (s_curr st) j ltac:(lia))). lia. }
  right. rewrite Hkeep, Hop, Hval.
  split; [lia | split; [lia | split; [lia | split]]].
  - apply root_repl_gives_prefixdet; [exact Hposv|].
    apply (repl_at_full (s_curr st)); [lia|]. apply classdone_repl. exact Hcd.
  - intros j Hj. exact (Hposv j Hj).
Qed.

(* ######################################################################### *)
(* S8.  The trip, the exit, the loop, the prologue                              *)
(* ######################################################################### *)

Lemma sub_step_cont : forall c cnt0 st st',
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> CtxLeafOk c -> SubSt c cnt0 st ->
  it_step c st = ItCont st' -> SubSt c cnt0 st'.
Proof.
  ltac2:(KReplay.run1z (kr_t_CfgBitsTblLeaf ()) [] "#VV0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp%cp%dp%ep%fp%gp%hp%ip'2p'3p'4p'5g0000g001PS10g002iS11Q11g004HS12f3f2O2g005^S13f4!s6$3g01S@f5O1g01TZS14f6f5f4O3g00<jS15g01V0g01WQf7f5O2g01Y1f4O1!sb$ZRf8f7!sZ%f3f0O7Q13!s9$5!sF$[mf9!sF$1O4g01]I!s5%!t,$:KS16Q15g00=DS17g00T9S18f7!t\$^dS19Q18f8O1g008mS1:f8O1O2O3Q!s_$Q!u^$XMS1;!sZ&`HS1<Q1;f8O1Q!sU%g00?AS1=!s<$!s:&!u}$;BS1>g00;`S1?!s}%!te$LRS1@!t/%g01aaS1Ag00\]S1B!t4&c:S1Cf:f8!tY/7g00a9S1Df7O1Q1D!t6$!sD0_ZS1E!sD%E!sD5^;S1F!sD%F!sD5P1S1G!sD%G!sD41dOS1H!sD%H!sD'@g00:fS1IQ1:!u-%07NS1Jf:O1O2!sa+enS1KQ!w;'0=bS1L!sI'!t8&O2!s$/g01fLS1MQ17!s%$!tT%AQ1B!w4%1ffS1NQ1Cf;f9!sl+g01h?S1Of0Q1Jf;!t:$N=S1PQ1Df9!sF$i[S1QQ1>Q1?!vA%9!w[$2S1RO3O3!uh-!v|&Q1R!s;0!vs$f0!s:0F!xq&YmS1S!vi%ZjS1TQ1F!tE%0BWS1UO2!te&!s>&n010!s#$2000!sx1!uE$Q!vR%!s0$Lf;O1O2S1V!sN0!wO$Q1PQ1Hf9O1Q!uR,f0O2S1W!yS&g0072S1X!tO+!z`&!sA%B>S1Y!sy'VQ1G!v4$3O1!s:%f0g01j;S1Zg00KTS1[Q!s%Og00L3S1\O1O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1k!}5+!wB'@`S1l!uR%=!uU&!{J'2S1m!v8-Q1mO2O6!z13O2i205curr'pB0120!s;%Q14f;!}=$3f0!vB'8!w3%9Q18f:!vm%:!#3:1Q1;!sA%<Q1;!w:'!tm';f;!s5&O2!te'!~y%Q!~t'!{T&!si$Cf=f;!~e0Q1D!sA%D!sk$!z_1!s?$E!s?4F!s?%F!s?4G!s?%G!s?4H!s?%H!s?'@Q!~G%!s<$Jf=!~B,!zi&!s?$L!s?'!sw&!w'1Q!~38!v7$!~-$>f<O2S1n!se&Q!~+'>O!{N%Df<O!{N/Q1Ef<!}z'o!}z6!sk$o!vA2;!}z6!sO$S!s3$!}p$!t6$!}k&!tL$!s9$!}k@!si$!v$$!s0$Lf>!z=%p!vu2;!uC&H!t3%!}\'Q!}W%!t;$!y4+6Q!}R,pQ1G!ud$3S1qO!}U+Q1ZQ!{y%!#3c%!s,$l!so%=!z7+!xh%2S1r!v^0r!{t9!{k1!{<-!sr$!{<$!u3$:!s,%!{<$<!s5&!{<C!si$n!wo7!xM$!ws5!xT'!wx6F!s?4!wN&G!s?4!w?&H!s?'!{6'!s<$!w>$O2Q1q!zoG!uj$!zo$?f=!{S%!s9$!zl&!vw$!zl$=O!zl3=!zl's!zl6!sk$s!uw2<!zl6!sO$!zl-!t6$!zl&!t7$!s9$!zl@!si$!zl$!s0$Lf!wv$S1t!vS2<!uC&H!t3%!zl2!t;$!xd+!zl/tQ1G!ud$!#9@,!zi,!s|$!u>&l!sl%=!yd+!xC%2S1u!v[0u!ziCQ14f?f>f<!#7T'!zq$!u-$!zq$!|j&!|$';f>!s5&!zqC!sX$CfAf?!#7/3!sA$D!v\$!w~1!s?$E!s?4F!#3U&!s?3G!s?%G!s?4H!s?%H!s?'!zw'!s<$JfA!#7/3!s?$L!s?'!sw&!{>G!w,$!{>$Bf@!sb+!{>+BO!{>'@O!{>3@!{>'v!{>6!sJ$v!v>2?!{>6!sO$!{>-!t6$!{>&!tL$!s9$!{>@!si$!u}$!s0$LfB!yb%w!vr2!}['H!t3%!{>2!t;$:!vX$!{>2wQ1G!ud$!{>8!}3&!s,$l!sl%=!so&!xb'2S1x!v[0x!{>Cg01k\fBfAf@f>f=f;O6!tY$Xf0Q1D!xo+g01m9S1yQ1CfDfBf!yC$B!s/$2O3pB1000i211jpB1121g01nTfC!s~$!|D%6g0201S1zQ1JfCO1!t'&Q1CfCfAO2g00LlS1{g00J@S1|Q1j!#EG'BO3fAO2O4g021JfD!t#$@f?f>O6!zn&!v+$JfD!t}%!z8%IQ1U!#F'$}!uF$g00?^S1~Q1>g00@;S20!}M%1S2!sd$F!v`$2!v@$g022gS23Q1JfGO1f!x?%{Q!th1FO3fEO2Q1~Q2!wU%>g00<ES24Q!s%%!t/'5O1S26O1S27Q1:fE!{9%!y/%YQ!t6%HO1f2!t35GO3fFO2S28O3O1g024?S29Q1CfIfGf3O3O1!wG%!s+/i221i!wS$2!s7%g025VfE!v\$!x[$O!zN'E!zN%C!zN&g0273S2:Q1EfD!t>$8MS2;Q1CfFfDO2Q1D!w-%S2<g00QOS2=!uq$!v>6EO3!sY%!v>'!ut%D!ut'g00NZS2>!wD&Q1G!sB'Q22O2S2?O3g00[GS2@!t^&Q2<Q2?O3O!uN,9bfF!uP$BfAO5!uL&!su$:!y$1!xv%!t\'!w7$!tV%!wG&I!xW<HO3fG!u?5G!x57J!x59IO3fHO2S2A!~=%!#36%f3Q1GfI!#6}$!~e%!tN6JO3fI!tN5I!u7+1PQ!ve%K!ve%!s@$!sU1!sB$!t}'!v]'!s+2!yE/;?fG!vw$!#7Y$!yE'G!vw%EO!#8i,PQ28!tj3F!tj5H!tj%F!tj7!wR+O3g02<aS2B!wY&!#8f%!tF$!sZ%E!w?'!{k&O2Q1G!s:$4!uF/g02>7fH!u<$!{]$!u:+!tW$!tq&Q1I!#6G%!t0$J!vY'!t3&!sq%!s^&!t\$!xe&S2Cg02?WS2DfJfIfH!vJ$0O6i233HrlpB0123Q2C!#8i+2A!v&,J!v&%!um$S2EQ2=g00QlS2Fg00S<S2G!td&!tz$!sV$O2S2HO1g00S\S2IQ18!sC%!{5'!sI$O2S2J!y@5!v}&S2K!zm'6!#5{'Q!sW%XQ2J!s]&2H!x%'!sI$2EQ2A!vH&PQ2AQ2K!xE&E!x53J!x5+!s$&!yk$3fFQ12fJfIO2fFQ13fK!s3$3fCQ13fLfKfI!tb&zQ1JfMO1Q1D!{2%B!s,%!{x3LO3fKO2S2LO4!#<k,P!s^+!yA'!{[&Q1H!s1$!#B^'IQ1:!sP%!t>$!{3,H!sf/!sB&S2MO3!v-&X!tp+!sf$O!#L3'7g02A5S2N!u'$Q1G!sE%S2OO!tX+3!sS/BNS2PQ!sE%D!sE-I!#A4-!t1,!wD$!s8%!tg-QQ1l!u7'6Q!#7^$KO1Q2;!vZ+D!tW'RQ!#7R$2L!zD&!u=$!tv+SO2Q2MO2S2T!tX%!#6t$!st$RQ!s;'!|>&PQ2S!xl3M!xl'Q2LO2g02ChS2UQ2QQ1;!wO,I!w&+PQ2M!ta$PQ2FQ2G!sj'!tc,!#Gb+!#<S,!uf$!t>0!s$;Q14fNfMfKO!zA$!ys$!w5&!si$B!s,%!ys3NO3fMO2!yp5N!yp/N!yp,N!yp4!sP$JfP!yp1!sf-!sB&S2V!yp1P!yp%N!yp0Q!yk%NQ1G!s@%S2WO!tS+!#ET,2PQ!s@%D!s@-!yf0N!yf4!ty/S2XQ1l!u,'!yf'N!yf+N!t&,2S2Y!yf&!v_4OO3fNO2S2Z!z#&!uL$!u2+[O2Q2VO2S2\!z#/!t5$YQ!s;'!z#,[!z#3P!z#,ZO2Q2UQ2XQ1;!wY,I!w4+PQ2V!yz3P!yz'N!yz>P!v5-!s$?!y:3O!y:/O!y:,O!y:4!sP$JfQ!y:1!sf-!sB&S2]!y:1Q!y:%O!y:7OQ1G!s@%S2^O!tS+!y:2!s@$D!s@-!y:0O!y:4!ty/S2_Q1l!u,'!y:'O!y:+O!t&,2S2`!y:;PO3fOO2S2a!y:&!uL$!u2+bO2Q2]O2S2c!y:/!t5$`Q!s;'!y:,b!y:3Q!y:,a!y:&_Q1;!wY,I!w4+PQ2]!y:3Q!y:'O!y:>Q!v5-!s$=Q14fRfQ!{|$0!yB0Q!yB/Q!yB,Q!yB4R!t8%T!yB1R!yB/!sB$S2d!yB1T!yB%R!yB7RQ1G!s@%S2e!xi%R!yB5!s@$D!s@-!yB0R!yB4!ty/S2fQ1l!u,'!yB'R!yB+R!t&,2S2g!yB;SO3fRO2S2h!yB&!uL$!u2+iO2Q2dO2S2j!yB/!t5$gQ!s;'!yB,i!yB3T!yB,h!yB&fQ1;!t-%!yB+R!yB&d!yB3T!yB'R!yB>T!v5-!s$=!tw$!w&1JfU!ss%I!s2&Q27O!#4#0L!s=$1=!x{,U!tX1!ux&!t#1l!t#-l!t#3!#W<%fT!sN'1Q1U!#L%'7!yw'lfV!#rr$Q1If0!sg$S2k!zb'fVf!s_'!#QN&41lpB1124!sn-!tb+f0O2S2lQ2kO2S2m!s@$U!sk%!#Kx,!sc'IQ1Ug00C5S2n!uA'!sz+!#OS%2nfV!x3'!sY,DUS2ofWf!yT$p!uy%2p!uu&!#L|-!w&'0fTg00F4S2qQ2o!vJ%!tB&!|=,0g00GJS2rfUO1g00HiS2s!sU:I!{H2TO3S2t!x-&!vd%u!u&&@!}B'tQ2u!}S/!w{&!xS'3!sN,!xu&>Q20Q!#Vz$vO1S2wO2S2x!#[V$!ye-!xw'!zP;4fVfU!}:$Q!yY3JfW!zZ-W!zZ9X!zZ2X!zZHX!zZ-X!zZ9W!sN'!zZ;Y!zZ&!zP-Y!zP2!zK0!z1+Y!z1>Q2n!tk'!z+6Y!z+2Q2ofZ!z#%y!z#&y!z#@WQ!yz%!uj$!t8&!yz-Q2r!sA%s!sK:!yp3WO3S2zQ!ye5z!ye5X!ye7zQ!yJ2X!wg-!yJ;!xm-Y!xm2Y!xmHY!xm-Y!xm9!xQ'!xm<Z!xm5Z!xmHZ!xmBY!xm<Z!xm6[!xm%{!xm&{!xm@X!xm&!uj$!ye'!xm1Y!xm+!sK6!xm3XO3S2|!xm6|!xm5Y!xm7|!xm3Y!wg-!xk94fZfYfW!#@}-Lf[!xu2[!xuH\!xu-\!xu9[!sN'!xu;]!xu5]!xuH]!xuB\!xu<]!xu6^!xu%}!xu&}!xu@[!xu&!uj$!t8&!xu2\!xu+!sK6!xu3[O3S2~!xu6~!xu5\!xu7~!xu3\!wg-!xu9!x=6]!x=-]!x=9\!sN'!x=;^!x=5^!x=H^!x=B]!x=<^!x=6_!x=$3!#A1$Q30!x=@\!x=&!uj$!y5'!x=1]!x=+!sK6!x=3\O3S31!x=5!s:%!x=1]!x=631!x=3]!wg-!x;74f^f]f[!~2%!xE3_!xE-_!xE9_Q1lf`!xE>a!xE5a!xEHa!xEB`!xE<a!xE6b!xE%!v7&32!xE@_!xE&`!wx%`!xE6`!xE+!sK6!xE3_O3S33!xE63!xE5`!xE73!xE3!sL$!w?%!}Z;!wh'`!wL&!wh<b!wh5b!whHb!whBa!wh<b!wh6c!wh%4!wh&4!wh@`!wh&a!wC%a!wh6a!wh+!sK6!wh3`O3S35!wh65!wh5a!wh75!wh3!sL$l!zJ'!wf34fbfaf_!},%!wp'bQ1lfc!wp>e!wp5e!wpHe!wpBd!wp<e!wp6f!wp%6!wp&6!wp@c!wp&d!wK%d!wp6d!wp+!sK6!wp3cO3S37!wp67!wp5d!wp77!wp3!sL$l!tC&!|X7!wH-f!wH5f!wHHf!wHBe!wH<f!wH6g!wH%8!wH&8!wH@d!wH&e!v{%e!wH6e!wH+!sK6!wH3dO3S39!wH69!wH5e!wH79!wH3!sL$l!z&'!wF14fffefc!|8%!wP-h!wP5h!wPHi!wPBh!wP<i!wP6j!wP%:!wP&:!wP@g!wP&h!w'%h!wP6h!wP+!sK6!wP3gO3S3;!wP6;!wP5h!wP7;!wP3!sL$l!tC&!{p7!ve+j!veBi!ve<j!ve6k!ve%<!ve&<!ve@h!ve&i!v@%i!ve6i!ve+!sK6!ve3hO3S3=!ve6=!ve5i!ve7=!ve3!sL$l!yG'!vc/4fjfifg!{5'!vm+l!vmBl!vm<m!vm6n!vm%>!vm&>!vm@k!vm&l!vH%l!vm6l!vm+!sK6!vm3kO3S3?!vm6?!vm5l!vm7?!vm3!sL$l!tC&!zR3!v@'m!v@<n!v@6o!v@%@!v@&@!v@@l!v@&m!us%m!v@6m!v@+!sK6!v@3lO3S3A!v@6A!v@5m!v@7A!v@3!sL$l!xz'!v>,4fnfmfk!z,%!vH'o!vH<q!vH6r!vH%B!vH&B!vH@o!vH&p!u{%p!vH6p!vH+!sK6!vH3oO3S3C!vH6C!vH5p!vH7C!vH3!sL$l!tC&!y`1!v+3r!v+6s!v+%D!v+&D!v+@p!v+&q!u_%q!v+6q!v++!sK6!v+3pO3S3E!v+6E!v+5q!v+7E!v+3!sL$l!xf'!yL,rfqfo!#<b-!v4,t!v46u!v4%F!v4&F!v4@s!v4&t!ug%t!v46t!v4+!sK6!v43sO3S3G!v46G!v45t!v47G!v43!sL$l!u`'!y8-!u6$t!u6&u!ti%u!u66u!u6+!sK6!u63tO3S3H!u66H!u65u!u67H!u63!sL$l!tC&!xB+vfufs!$Q_+fv!u>&w!tq%w!u>6x!u>+!s0$nfx!u>>wO3S3I!u>6I!u>5x!u>7I!u>3!sL$l!tC&!wL1Q2rfy!tl+!s0$nfy!tl>xO3S3J!tl6J!tl5y!tl7J!tl3!sL$l!tC&!w&&zfyfw!$Uc,2rf{!tt+!s0$nf{!tt>{O3S3K!tt6K!tt5|!tt7K!tt3!sL$!sS$!v`-!tE3|O3S3L!tE6L!tE5}!tE7L!tE3!sL$!sS$!v9'~f}f{!#:#'!tM0~O!#Xk5!sI0p+01@O3S3M!t_4p+01A!tb7M!tb2!sO+!sY'!v,+!tA<AO3S3N!tA8B!tA7N!tA6B!tA+BO1!v%$p+01C!s7$!uM&f0!tR>CO3S3O!tR8D!tR7O!tR6E!tR+!$Ho%!#fB3:!sv&!s\&!s5'!#a%-!#8>&18!sR-X!s5,!#lr&!sq,!z-,g00UXS3P!tQ$!sI/S3Qg00VoS3R!s|-6Q1XQ!s8+Q1PQ3Q!sa3!x,,!#Gm$!v6%;p+01Ff!sl$!$ur&MS3Sf!tg'!$IT%U!$[<'!s@3=!t=$!tx$G!s@/!s731O2!tq&!sE,f1!$[r2!$\$2!#IW3!u,%{!xf5EO3!ua%2S3TQ2=!$,n&!uw,!wP1!$-y-!wI1!yO%2@!x{&FO1Q!z9%DO1Q3TO!$b[-7Q1F!sA'1U!z10E!s>+!sm'!sE0D!s]:G!s>+>Q!$XO'!s%o6O1S3UO1S3V!w]$!s$TS3WO3!{]1!uY,!#>?3!v@0!v$2X!w%/!|a/!|J%!#uz%!t%+S3X!vV,!t00!vS'g00bXS3Y!|t-3X!#94-!yF%g00c8S3Z!xF'!sg,O2O1S3[!~5%3[!uO7!s$3!#4P%!sh$!u`&!zH$AQ!#3:6!$S4+!s5'!#3:<GO!#3:/G!#3:1!$Y-'!s^&!};%H!sD/S3\!}'&GO!#302G!#30%\!s\3!#30=I!#30+Q!#3',!$UC%!#3'5!s@&!#3',J!s@/!s73!#3'+!sE,!#3'nH!wa%GO2S3]!#3'2!ur$!wA1!#3'3!$]B/!#3',I!#3''GO1Q3]!#3'7G!#3'9G!|%+I!#3'6G!#3'9!t8$!}A0!so1!z`-!tV6!t>2X!u?/!ua,Q!}A5!t%$S3^!tl,!}A5!ti$Y!zv-3^!}<5Q!}7+G!s],!}7%_!}7&_!uE7!s$3!|H6HO!|H0H!|H2!$c9+!|H/I!sD/S3`!zH&HO!|H3H!|H&`!s\3!|H>J!|H9JO!|H;!s@&!|H-K!s@/!s73!|H,!sE,!|HoI!|H%HO2S3a!|H3H!|H-!vM&!|H4!$by,!|H0J!|H+HO1Q3a!|H8H!|H:H!{0+J!|H7H!|H:H!|H4!so1!yq1!tV3!t>2X!u?/!ua,!|H6!$b\$3b!tl,!|H5H!|H/!s3$b!|H?H!s],!|H%c!|H&c!uE7!s$1!#:W%K!sM$!sk%!$$e,!|Y'!zF&X!s5,!|Y0!t-+!|Y0L!sD&!$^Q$3d!zY&!$_l+X!s8,!{G$d!s\3!|Y>M!|Y9!$`L%!|Y6!s@&!|Y-N!s@/!s73!|Y,!sE,!|YoL!|Y%KO2S3e!|Y3K!|Y-!vM&!|Y4KO!|Y9M!|Y+KO1Q3e!|Y8K!|Y:K!{A+M!|Y7K!|Y:K!|Y4!so1!|Y<!t>7X!u?/!ua,!|Y6!$f5$3f!tl,!|Y5K!|Y/!s3$f!|Y?K!s],!|Y%g!|Y&g!uE7!s$1!{c0M!u2&L!tr%h!yc&L!{c4L!{c&h!s\3!{c>N!{c9N!{c<N!{c4O!s@/S3i!s:3!{f,N!{f'O!{foM!{f%LO2S3j!{f3L!{f-L!{f:L!{f:N!{f+LO1Q3j!{f8L!{f:L!zN+N!{f7L!{f:L!{f4!so1!{f<!t>7X!u?/!ua,!{f6!x&&k!tl,!{f5L!{f/!s3$k!{f?L!s],!{f%l!{f&l!uE7!s$/!#9?%O!sK$!si%!#]N%3i!y`/!{c0!$ai%!zQ%P!ue&O!z/'!s7/!{t>Q!{t9Q!{t<Q!{t4R!s@/!s73!{q,!sE,!{qoP!{q%OO2S3m!{q3O!{q-O!{q:O!{q:Q!{q+OO1Q3m!{q8O!{q:O!zY+Q!{q7O!{q:O!{q4!so1!{q<!t>7X!u?/!ua,!{q6!$jl$3n!tl,!{q5O!{q/!s3$n!{q?O!s],!{q%o!{q&o!uE7!s$/!{I0P!{I/Q!u=&P!y_'!s7/!{I>R!{I9R!{I<R!{I4S!s@/!s73!v[$p!u$&!sH,!{LoQ!{L%PO2S3q!{L3P!{L-P!{L:P!{L:R!{L+PO1Q3q!{L8P!{L:P!z4+R!{L7P!{L:P!{L4!so1!{L<!t>7X!u?/!ua,!{L6!$kj$3r!tl,!{L5P!{L/!s3$r!{L?P!s],!{L%s!{L&s!uE7!uO/4p+01S!sI$!sg%3f0!{],RO1Q3p!{6;U!{69U!{6<U!{64V!s@/!s73!#7Y+!sE,!{3oT!{3%SO2S3t!{33S!{3-S!{3:S!{3:U!{3+SO1Q3t!{38S!{3:S!ys+U!{37S!{3:S!{34!so1!{3<!t>7X!u?/!ua,!{36!t%$S3u!tl,!{35S!{3/!s3$u!{3?S!s],!{3%v!{3&v!uE7!uO2!zc4V!zc9V!zc<V!zc4W!s@/!s73!zc,!sE,!zcoU!zc%TO2S3w!zc3T!zc-T!zc:T!zc:V!zc+TO1Q3w!zc8T!zc:T!yK+V!zc7T!zc:T!zc4!so1!zc<!t>7X!u?/!ua,!zc6!t%$S3x!tl,!zc5T!zc/!s3$x!zc?T!s],!zc%!$o2%3y!uE7!uM,4p+01W!sG$!se%!$@],!zt-X!zt9X!zt<X!zt4Y!s@/!s73!zt,!sE,!ztoX!zt%WO2S3z!zt3W!zt-W!zt:W!zt:Y!zt+WO1Q3z!zt8W!zt:W!y\+Y!zt7W!zt:W!zt4!so1!zt<!t>7X!u?/!ua,!zt6!t%$S3{!tl,!zt5W!zt/!s3${!zt?W!s],!zt%|!zt&|!uE7!uM6!xY6Y!xY%XO2S3}!xY3X!xY-X!xY:X!xY:Z!xY+XO1Q3}!xY8X!xY:X!wA+Z!xY7X!xY:X!xY4!so1!xY<!t>7X!u?/!}\/!xY4!t%$S3~!tl,!xY5X!xY/!s3$~!xY?X!s],!xY$4!$k^%40!uE7!uK'4p+01[!sE$!sc%!$t`,!xj6[!xj%ZO2!xg3Z!xg-Z!xg:Z!xg:]!xg+[O1!tF8\!tF%[!sa%!y'4[!y':[!wk+]!y'7[!y':[!y'4!so1!y'<!t>7X!u[/!ss'!y'8!t%$S41!tl,!y'5[!y'/[O1Q41!y'?[!s],!y'%2!y'&2!uE7!uK,!wa+^!wa+\!wa:]!wa%\!wa:\!wa:\!vI+^!wa7\!wa:\!wa4!so1!wa<!t>7X!u[/!ss'!wa8!t%$S43!tl,!wa5\!wa/\O1Q43!wa?\!s],!wa%!$l=%44!uE7O!}d,_!sC$!sa%3f0!wr,`!wr+^!wr:_!wr%^!wr:_!w;&S45!wu3_!v]+a!wu7!s`,6!v53_!wx&S47!w{,!su1!w{<!tD7X!s8,!ss,!w{8!t%$S48!tr,!w{5_!w{/_O1Q48!w{?_!s],!w{%9O2S4:!w~$9!uH7!uL+!sv0!u-0!v2/!$2n;!sR&X!tx-!ua&!sq,!sa+!#o4&a!sD/S4;!#D0%!v#,X!s8,Q1PQ4;!s\31O!#M~;a!#F08!$tx%!#F05!s@&!#F0,c!s@/!s731!#F0'!sE,!#F0na!{r%_O2S4<!#:l2_!#:l,!vM&!#:l3!w:+O!#:l0b!}=+!yf$<!|y+!|d?b!{F'!|O%!|:9bO!|:Hb!|:4b!|:D!t%$S4=!|:Q=!us'!{i2!tw0!s$3!#4u%c!sO$p+01`!wP%YQ!|37!yL&I!s5,!|3=!tE$!|3,b!|32!td+Q!|3/d!sD/S4>!z3&bO!|33b!|3&>!s\3!|3>d!|39!$y;%!|36!s@&!|3-f!s@/!s73!|3,!sE,!|3od!wa%bO2S4?!|33b!|3-!vM&!|34!xx,!|31e!|3+bO1Q4?!#:-7!w8$!#>z5b!{Q+e!#:'6!s]6G!s>'!#>z0!so1!z`-!tV6!t>2X!u?/!ua,Q!|i5!t%$S4@!tl,!|i5b!|i/!v0$@!#9}>b!s],!#9}$!%ms%4A!uE7!s$3!|H6cO!|H0c!|H2cO!|H7e!sD/S4B!zH&cO!|H3c!|H&B!s\3!|H>e!|H9!$~;%!|H6!s@&!|H-g!s@/!s73!|H,!sE,!|Hoe!|H%cO2S4C!|H3c!|H-!vM&!|H4!w:+!|H2f!|H+cO1Q4C!|H8c!|H:c!{0+f!|H7c!|H:c!|H4!so1!yq1!tV3!t>2X!u?/!ua,!|H6!t%$S4D!tl,!|H5c!|H/!v0$D!|H?c!s],!|H%E!|H&E!uE7!s$1!#:W%g!sM$p!#5t$!$;{4!zF&X!s5,!|Y0!}P+!|Y0h!sD&!uh&F!zY&fO!|Y3f!|Y&F!s\3!|Y>h!|Y9!%'D%!|Y6!s@&!|Y-j!s@/!s73!|Y,!sE,!|Yoh!|Y%fO2S4G!|Y3f!|Y-!vM&!|Y4!xB,!|Y1i!|Y+fO1Q4G!|Y8f!|Y:f!{A+i!|Y7f!|Y:f!|Y4!so1!|Y<!t>7X!u?/!ua,!|Y6!t%$S4H!tl,!|Y5f!|Y/!v0$H!|Y?f!s],!|Y%I!|Y&I!uE7!s$1!{c0i!u2&g!tr%J!yc&g!{c4g!{c&J!s\3!{c>i!{c9i!{c<i!{c4k!s@/S4K!s:3!{f,i!{f'k!{foi!{f%gO2S4L!{f3g!{f-g!{f:g!{f:j!{f+gO1Q4L!{f8g!{f:g!zN+j!{f7g!{f:g!{f4!so1!{f<!t>7X!u?/!ua,!{f6!t%$S4M!tl,!{f5g!{f/!v0$M!{f?g!s],!{f%N!{f&N!uE7!s$/!#9?%k!sK$p!#58$!$;{$4K!y`/!{c0!uZ$!zQ'l!ue&j!z/'!s7/!{t>l!{t9l!{t<l!{t4n!s@/!s73!{q,!sE,!{qol!{q%jO2S4O!{q3j!{q-j!{q:j!{q:m!{q+jO1Q4O!{q8j!{q:j!zY+m!{q7j!{q:j!{q4!so1!{q<!t>7X!u?/!ua,!{q6!t%$S4P!tl,!{q5j!{q/!v0$P!{q?j!s],!{q%Q!{q&Q!uE7!s$/!{I0k!{I/m!u=&k!y_'!s7/!{I>m!{I9m!{I<m!{I4o!s@/!s73!v[$R!u$&!sH,!{Lom!{L%kO2S4S!{L3k!{L-k!{L:k!{L:n!{L+kO1Q4S!{L8k!{L:k!z4+n!{L7k!{L:k!{L4!so1!{L<!t>7X!u?/!ua,!{L6!t%$S4T!tl,!{L5k!{L/!v0$T!{L?k!s],!{L%U!{L&U!uE7!uO/4p+01o!sI$p!#4t$!$;{-mO1Q4R!{6:20!{6820!{6;!s@'!{6,22!s@/!s73!#7Y'!sE-!{3n20!{3%nO2S4V!{33n!{3-n!{3:n!{3921!{3+nO1Q4V!{38n!{3:n!ys'21!{37n!{3:n!{34!so1!{3<!t>7X!u?/!ua,!{35!t%%S4W!tl,!{35n!{3/!v0$W!{3?n!s],!{3%X!{3&X!uE7!uO2!zc41!zc91!zc<1!zc43!s@/!s73!zc,!sE,!zco1!zc%oO2S4Y!zc3o!zc-o!zc:o!zc:2!zc+oO1Q4Y!zc8o!zc:o!yK+2!zc7o!zc:o!zc4!so1!zc<!t>7X!u?/!ua,!zc6!t%$S4Z!tl,!zc5o!zc/!v0$Z!zc?o!s],!zc%!%&|%4[!uE7!uM,4!y7$!sG$p!#41$!$;{6!yY$!zt63!zt<3!zt45!s@/!s73!zt,!sE,!zto4!zt$22O2S4\!zt2!v9$!zt&!vE%!zt5!v]-!zt15!zt'!xe$4\!zt7!y$%!zt5!s>%!sm'!zt4!s]7G!s>'!zt0!so2!zt;!t>8X!u?/!ua,!zt6!t%$S4]!tl,!zt4!ti%Y!vj,Q4]!zt>22!s],!zt%^!zt&^!uE7!uM6!xY65!xY%3O2S4_!xY33!xY-3!xY:3!xY:6!xY+3O1Q4_!xY83!xY:3!wA+6!xY73!xY:3!xY4!so1!xY<!t>7X!u?/!}\/!xY4!t%$S4`!tl,!xY53!xY/!v0$`!xY?3!s],!xY%a!xY&a!uE7!uK'4p+027!sE$p!}}%!$;{>27!xj%5!$;{3!y_$!xg'5!xg:5!xg:9!xg+!vX$!tF68!tF%6!sa%!y'46!y':6!wk+9!y'76!y':6!y'4!so1!y'<!t>7X!u[/!ss'!y'8!t%$S4b!tl,!y'56!y'/6O1Q4!%&w>26!s],!y'%!%&w%4c!uE7!uK,!wa+:!wa+7!wa:9!wa%7!wa:7!wa:7!vI+:!wa77!wa:7!wa4!so1!wa<!t>7X!u[/!ss'!wa8!t%$S4d!tl,!wa57!wa/7O1Q4d!wa?!s]-!wa%e!wa&e!uE7O!}d,;!sC$p!{|%!$;{,2<!wr+9!wr:;!wr%9!wr::!wr::!vZ+=!wr7:!wr::!wr4!so1!wr<!t>7X!s8,!ss,!wr8!t%$S4f!tl,!wr5:!wr/:O1Q4!%&s>2:!s],!wr%!%&s%4g!uE7O!&~r$E>!wG5=O3S4hp+02>p+02<p+02;g00e2S4i!u9$!uQ$!'4V%XQ1UQ2!uD$j!tf$U!sF&=!sF-!uq&!s>$>!tU%!#C='00!%lo'!sl$kg00eZS4lg00f6S4m!sa,?O1f1O3pB0000i252HapB0125Q4kQ4l!tM'~!sX0O2S4n!%fp/5Q!u>&E!t^+Q!u3,E!s^+!u31!s>$@!u36!tJ%!tv&!sL$A!tv/!tp=!sR'O2S4o!tp9!#:7,!uA&p!t{0!sF-!ti$S4q!u-3!sI-!t:&r!u9A!sW-!'2N$4s!uDF4sO2S4t!u=827O2S4u!u-,27!yQ,u!tZ1S4v!t]027!tK3S4w!tN0!sh0!sF$x!tF'wO2S4y!tF-w!tF,x!tF3z!tF1w!tF5{!tF1x!tF3|Q!|//E!yo2!s;$F!{|:G!yoC!sL$H!yoI!sR'O2S4}!yoD!sO&~!yo;!%KL$50!yo>!%BM$51!yoL!%@<$52!uDF52O2S53!u=;1lp+02!%2A'2!%4`%!uA0!sJ%M!sJ+!%:q$54!uH5!sP%N!sP+!%2[$55O2S56!uRA!sa%!%'#'2!&m,$57!uYG7O2S58!uY9!tV,!uJ-!t0,!u81!s>$!&uo$59!t~?!sO$Q!yeI!sR'O2S5:!wN<:!vX1P!wN7:!vA1!sz&;!wN6:!sj&!sP&!$}j$5<!ywC!s^%Q!s^+S!s^%=!wKG=O2S5>!|=?!tY/?!|=6!tA/@!|=9!sI$!&n$$5A!|=G!sW$!$xT$5B!u=GBO2S5C!u=217g00fZS5Dg00g:S5EO1g00gfS5FQ!s3&hdS5GQ17f!t:$Hg00i`S5IQ1!'bJ$j>S5Jg00jbS5K!s;'kMS5Lg00klS5MQ5Mg00lLS5Ng016`S5OQ!sQ&Q5LQ!sG$Q5Ng00llS5P!sB:mPS5Q!'ct$7DS5RQ17!#@+&O2S5Sg010GS5Tg00n;S5U!sF$?O2S5VO4g00oES5WO7S5XQ!t29Q!t,$Q5VQ5TQ!t-%2!}7$YO4Q!sa%ZO7S5[g00oeS5\Q5MO1Q5[O8g011R!sz,NO2S5]g0124S5^f0f2g012fS5_Q1Sg013@S5`O2S5aQ15!s9&`f0f2O2Q5`O3dg014L!u7$Uf1O3S5bO4S5ci264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!y&$9Q!#`G%!#DT-!xA%dQ1If!#<|%5e!y809f0!|J&SO1f|O2i2:7__arith!t3$:i2;6__sat3!s6$;i2<!s6%4!s6$<i2=!s6%5!s6$=i2>!s6%6!s6$>i2?!s6%7!s6$?i2@!s6%8!s6$@i2A!s6%9!s6$Ai2B7!s6$10!s7$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E!s7&!tr%Ei2F!s7&!ts%Fi2G!s7&!tt%Gi2H!s7&!tu%Hi2I!s7&!tv%Ii2J!s7&!tw%Ji2K!s7&!tx%Ki2L!s7%2!tx%Li2M!s7&!tx%Mi2N!s7&!tx%Ni2O!s7&!tx%Oi2P!s7&!tx%Pp+026O!#J/'{Q!#H`$;O2Q!'Af$!s6%<O!#Wj6!'`U%O!'s7$5HS5f!#3O%?O1!#@2/=O!#@25>!#9N,!#Ga/!#?{8@!#?{M!#E{$5g!#6d8!#HI,!#H^1@!ta/o!ta?!sU$B!#HOM!#Fb$5h!ta84q!tZ/4r!tS,t!#@xIC!t,%i!#7aFiO2S5j!tW3uQ4vQ4wQ4xQ4yQ4zQ4{Q!#EA1F!x57G!vR/}!x5DI!x5N!#DA%k!vR850!tZ/5!tS,53!vRJ!%T}$5l!vRGlO2S5m!tW94!tW05!tW,8!#?+Alp!#?d/!#B/%n!t^GnO2S5!#O49!#C<,!#CQ1P!wr-!#BB/!#C?8R!#C?M!#@>%p!vA9;!vA0<!tS,>!vAB:!t&&!#@a0q!vAGqO2S5r!t^9@!t^0A!t^,C!yRE!tW$!%3R$5!#QiF5sO2S5!#Qi1p-0Q17Q5DQ5EO1Q!#AU%Q5HQ!#AA%Q5J!#?<8!#@{7Q5Xg010nS5u!sE7f3O6S5vO7S5wQ!#?P'!#@E?!#AG$UO2S5xQ5TQ5V!#@E'yO8S5zQ5]Q5cpB212!#:s$!#:h$8!#>]$i2Q4__p!#>k$QS5{!ug&16Q2l!#>f$|!vD%!s3%}!v;-9!s+$QS5~!&5B%!w8'!#U#%!s5'p+01nO!#:y$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!#M=7?O!#Kh$5f!yW0!#:A$60!#6_/>!#6_6!#[k-!#:q/!#6_8A!#6_M!#ZH$61!#3N8!#;Y,!#;n1A!ta/h!ta?!sU$C!#;nM!#:g$62!ta84r!#;n/s!tS,j!#8BI!&62$63!t^F63O2S64!tW3!#;nEG!x57H!vR/k!x5DJ!x5N!#Xf$65!#5B8!tZ052!tS,m!vRJ!#Wn$66!vRG6O2S67!tW95!tW0!#`&+5o!#8SAlp!#St/!#T~$68!t^G8O2S69!{F9!#;Y,!#;n1Q!wr/p!tl?!sU$S!#;nM!#Tf$6!#X/85<!vA0=!tS,r!vAB:!t&&!t4&!#Tx$6;!vAG;O2S6<!t^9A!t^0B!t^,!#EnE!tW$W!tW%!#XhF6=O2S6!#Xh1!#;nsvQ5ZO7S6?!#;NIxQ5Tg017gS6@!s7$YQ5VO3S6A!#;V&6BO8!#;S@!#;K%6C!#;K'f1!'Bj$6D!uy'=!#hQ$2S6EO2S6F!u{-!#;V&6G!#;V%!#qJ%!w$-!s2,!$6W$!#;[~!#;[`60!#;T&4p!#63/?!#636!#NO-!#:E/!#638B!#63MBO!#gn0!~w-!#;&,!#;?1B!t^/!#qXDD!#;?MD!t^<4s!}<0i!tP,4!#7hIE!}<%H!}<GH!tT5!#;9EH!x+7I!vL/5!x+DK!x+NK!vL<5!#g5/5l!tP,7!vLJ!#kT$6I!vLGI!tT;7!tT0n!tT,9!#7pAlp!#L`/!#Mn$6J!t[GJO2S6K!{:9!#:v,!#;31R!wl/!#O{DT!#;3M!#Nm$6L!vA9=!vA0!#yH+!#:'/!#;3;!%[R'!#NJ%6M!vAGM!wv;B!t[0!#E0+6>!yLE!tT$X!tT%N!tTGN!tT46CQ!#8,3:!uS+!s2,p!&X?$pB!#8,~!#8,]4pO!$'y$FdS6O!#7l+!#83/1!+4~%!sB6S6P!sv$!s8'!sL,O2!s`2A!sD1!s],!sy,!#Kn%!sX'B!s?1S6Qf0Q6Qf0i2R1H!wu$Rf0O1!sq,!t2,BO!+U7$dSS6R!sy,C!sG1f@!t9-!#5v-CO!#5v5!&[I+!#530!#7U%S!#60CF!#60M!&Qi%!~z7Ep!$#-5E!s[+S6T!ts1!sA$!&P]$6U!ts?!sO$H!#;KMH!ts=!#7G,!td&V!t~0!sF-!ti&W!zZ3~O2S6X!u#>50!txF50!#;hW!#bL$6Y!xs3M!xs:!#9|%Z!t}1S6[!xv6O!w%5S6\!xy<O!w+5S6]!w/6!$#C$6^O2S6_!w29!#c;$6`!u:3!sI-!#Nn%aO2S6b!uE3c!#6O6!s]$!#;@%d!uP5e!#6R6d!uI5f!uI,!#<E$!#M7+!#NE%g!yY2!sM%!#9Q+!#:_%h!uT5!sP%U!#N02iO2S6!#W3A!sa%V!#:^2k!#90FkO2S6l!|09!tV,!#=y2V!yz5!#N\-!#U_?!#:{&!#>3KXO!}z>!xI%!vU,!tP&n!wN3:!vA1!#<K%o!wN6:!sm&!sP&!%jM$6pO2S6q!wNB:!t%&!sa&!%eU$6r!wNGr!#4U@!tY/s!#4U5!t>/t!|I9!sI$[!sI%uO2S6v!uDA!sZ+\!sZ%w!u=GwO2S6!$8o1p-0!s%8Q1!+J\$!#T<3g00hFS6y!sA$GQ17f2O2S6zf1Q!s;%!sA/3O2S6{f3g00iBS6|Q17O1O4S6}f3Q!s5-~O4S70!#U<C[!#Tu+!sH8g02GIS71!#UzO!#Ug?UQ17Q24Q20Q!+F$+72O1S73O2S74Q5T!sL'!sF&2S75!#V+&76Q!#kj95O6S77O7!teX75g00n^S78Q74!t:+9!t:;6O6S7:O7O7S7;!vaBQ!v\R!t@97O6S7<!s[R8O6S7=!s[R9O6S7>!s[R:O6S7?Q76O7!s$%!sfR;O6S7@!s[;!wO=<O6S7A!tA%S7BQ!$1}-O8O8S7C!#pwBS4__x!+PJ$Si2T4__x3!s4$T!s+$Qi2U4__p!sH%Ui2V4__p!sH%Vi2W4__p4!s4$Wi2X4__p5!s4$Xi2Y4__p6!s4$Yi2Z4__p7!s4$Zi2[4__p!tR%[!#38D2m!$S&&I!+y$$S7Df4O!$P[$Xf2!~u$7Ef5O!sB$F!sT%f7Q16f8Q16f9Q16f:Q1If4!sR%GO!$RP+f;!sn&3f4O2S7Hf<!sB%S7I!$3h13O2!tR$!$3e$7JO2S7K!#6U-!#5`,!#_^$S!s+$T!s+$Q!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[S7L!%I|+!#;d,!#7D$7!%9i%!#8R$!$SY2Z!$SY-ZO1Q7!%9i>2Z!s],O2S7NO1S7O!#Lf$7O!tE/!vO'!$Uv,ZO!tg/3!tU5W!s;,!u#'!$WH%!$W|,!sl:F!sW1!u['2NQ7NO1!sb,!sC0P!sC&D!sC1!#Rv,E!vW1!+/F%!tV52S7P!#BK%!%qQ'2:!sQ-2;!v`'!t?02S7QQ!+/X8p+02!%{4$2ZO2S7R!+/^$!t1&!wN1SO2!x#$S7!+C=-!t='7QQ7!+C@27SQ6xO2Q7R!+/S$7P!$u%%!%{i%!sP$H!u#+PQ7!+C,2!ub'!tY0!$?~+!#F=2\!vN3UO2!s$7!x?'!tJ+7MO!$}_&!w:0!s:&YO1fgp+027fjO!#W5$:!#V]Xi2\!$9h%!$;Q$\i2]!s7&!#5c$]i2^!s7&!#5n$^i2_!s7&!$;Q$_i2`!s7&!$;Q$`i2a!s7%3!$;Q$ai2b!s7&!$;Q$bi2c!s7&!$;Q$ci2d!s7&!#Yr$di2e!s7&!$;Q$ei2f!s7&!tx%fi2g!s7&!tx%gi2h!s7&!tx%h!vw,!xT$B!v\&!#h3%!$z_%!s;,!sE1!$zg+!sH;!$zo,D!s@/!s731S7V!$zr'!sb%7V!$zl@g01:2S7WQ10!u3&CO1!s3$5Q!+dM$!t+$!'04%!u@1D!tv+!#|{$7X!uC6!sK2!uC0F!s@/!s731S7Y!uC+!sb%7Y!u51S7Z!uF3i2i1zpB012if0!+mQ$!tT4!tR$;!v[/D!|l1S7!~y&5!$AH+!sp97[!s3&CO1O4!v?3!#\B+C!xY:!sH4!v<-E!s@/!s731S7\!v<+!sb%7\!xYAQ7WQ1SQ7X!tS$!uL1!'0u'!s0%!v>'F!s;,!#4+0!s<$EO1O4S7]!uK%f0!uV6E!s~+!#^I$7^!uY0G!sC/!s731S7_!uY+!se&`Q7_!u\Ai2j1b!xo$jf0g02GmS7ag02HM!xZ-1!xF5!tx0!ux,E!tp/!ux4D!xd$7Z!v{,^!v{6G!t%+G!t%/G!s;,!t%6F!yg,f0!vS0H!w[/!s731S7b!vS+!w}%7b!%-A4!v=%Q5`g02I!wi/!v8,7]Q7`O3g02ISS7c!t2,!u,/g02J5S7d!ui'!sJ63!x|,!sc2O2!sA,!vB,!$0,%SQ!s|2H!sH+I!#@%-!v?$!vt-!'%p%2!+X+1S7e!sG2!$0:$7f!v;1!w00L!sQ/!s731!w,+!sp&gO3g014kS7hi2k3Hc'pB112kf1!u>0!'0U'!s^$3S7i!w7'eQ7gO3Q6YQ6[Q6\Q!#`X+Ep!#a~'7j!#fY2!$_}5!s>$!$^P%!#G4-S7k!#fV5!$_}5S7l!#fY;QO!#bS47mQ6_Q6cQ6eQ6f!#duG!#_N$7n!#du2!#]y5!s>$W!uE7o!#dr5!#]y5S7p!#dr;!#]|5S7q!#dr5!#]Q$7rO2S7s!#dr8!#[o$7!#[O9!sI$!#E&%u!uB5v!#do;!#\'$7!$m847x!uM67w!uF5y!uF&7UO2S7z!#dY5]O!#D+&!+6Y'!#dV6^!sM+!&9v'!u<1{!#dS8!&-='2!&3t$7|!uC5}!uC7|!uC5~!#dV/!&<j$80!#dY2_!y^5!s>$`!y^681!#dY5a!y^682!#d\;a!y^683!#d_2!v^,!tV&S84!#d_5!vM,a!wT::!sj&!sM&b!wT885!#dY8a!s^+!%}s$8!$=i3S87!u`686!uY58!#d_5!&0;$89O2S8:!#db8!tG&;O!#db<d!uJ9<!#d_;!&&i$8!$9Z3S8>!uC7=O2S8?!uF3@!#XS:!#X\5!s%$g01K4S8AQ5Eg01KTS8Bg01L@S8C!sD%N;S8D!s1&dS8E!s1%OE!#:9&8Fg01MRS8G!sw$eO2S8HO3S8IQ!s9&dO2S8JO3g01OcS8KO2Q!t>$Q8BQ!t4$Q!t/$Q8F!sX'fO2S8LO3S8MQ8HO3Q!s[$!#fn%O3O3!$<0'!#fX-!s+5!#fj$5O2S8Nf5!#fV,8O!#fe-f2!s2-5!sh64O2S8P!sh1Q!s5/O4f1!s4,!#gUC!#fXE0!s%&72O1S8RO1S8SO1S8TO2S8Ug01:NS8V!sT&8RO2S8W!#eG&8X!#dzB!tP@8UQ78Q!su-Y!suD!#i8VSQ5TQ8U!t4&!taD5TQ!$n2'O7S8Z!#gVq!tM@W!$V:08[Q7<!#jAY5V!v|2\!#f,;!#hA;!#g~=!w9E!yw+73O1S8]O2S8^!t\+_Q7?!#hK&O7!w&q!#hh=A!#i_Q=O6S8`!s[R>O6S8aQ8[!#j|Y?O6S8b!s[;8\!s^;@O6S8c!#j|%8d!|\~!yl,e!{8H!|_/f!#3;_!$xo%!yr$72O2S8g!tZ+h!t$D!#v>,!va9AO6S8i!#nK$O8S8j!s1'!$KyES!s+$Ti2l4__x!#m{$li2m4__x!#m{$m!s+$Q!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[i2n4__p!t-%ni2o5__p1!#=G$oi2p!s5$!$al$p!#=$R!#]S%4f2O3S8kQ1Xf5f!+qk&!#mY+6O2S8lQ1If!+Ao$S8mO2S8n!#oH+!s\$S8of8!sc&Xf3!#;S$p!#o2-6Q8lf;O!#e<,@Q16f=Q16f>Q16f?Q16f@!t8$!#;P$!,Py'Q16f!'aE$Xf4!t`%rfB!sB+!t}/7O2Q1If!$~|$O2S8s!sw%!u0$tQ8sfG!#A_-!s+J!#p+6!+mW$m!s+$!#p8M!s+$n!s+$o!s+$pf0Q7h!#pJ5!#C/%!&~d%2!&=P62!&=P-!s3$8!&~d>2c!s],O2S8vO1S8w!vP$Q8w!tE/!s$%S8x!t<'F!t/'!sK,3S8y!t[5WO3S8z!s>'!u0'Q1UO3S8{!s>'E!su8|!t<5!s]$}!#o`2!s`12S8~!#MX%!&>w%!#o`,c!#o`-!s^$!vl,S90!#o`=!&Nv$2cO2S91!#o`+eO1!vd092O2!w=$S93!#o`1cO1Q90Q!s>'1!#o`&92Q8?O2Q91!#o`$8~!#Ym%!&F-%!sP$H!u#+PQ8u!#o`5e!#o`,!y3&!#o`:e!vN294O2S95O!#o]/S9!#tD,8v!vI03S9!#37%Q2N!sC&E!sC-8!x$'!u++8uO3S99!#Mb%b!sW/!s:&!s0$!tm5fHfPfpp+02@fsp+01Mp+01Pp+02=O!#p`$!#plY!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#8<$d!s+$e!s+$!%1r$g!s+$hpB012ki2q1E!s1$q!$G2$YQ7iO!#]c&7f!#]D$7W!v;$!xR$!#^]&!#_b%!#7-&!#_;0!'YF%!$A=$!s73!#_;+!%AN$!#c1$if0!#jy2K!w2+!'LO%!#hI3!sH4!tR-M!tR3M!tR=!sE/KO1O1S9:!#hQ>S9;fe!tR-!#`]-7jQ7kQ7lQ!#^nI7nQ7oQ7pQ7qQ7sQ7vQ7xQ7yQ7zQ7{Q7}Q7~Q80Q81Q82Q83Q84Q85Q87Q88Q8:Q8<Q8>Q!#R0<!#;t&!$e,4!$6o,!$-6%^f0f2Q5aQ5bO4S9!$Pu$!#>nA!s+$!#>RMQ7Lf0Q8xQ8yQ8zQ8{Q8|Q!#5y$98!s+$7Q!$#%6!#3%$96!~K'=Q!}T+!#6M/!}h,!}<+!#zs`!s+$!},lO2!#kC'9;!zn8!|g%9:!z`+!$^<$3g02JXS9>!{+,!s0&MO!#kk$K:S9?Q1X!sG9!vp$!s5'!|C0!|~+!sX2O3!sA,!sZ,!'Ty%SQ!t:/!'WX'!#hw&I!s5,!s^1!#l?0!~/4P!sV+!'TY32R!s@/!s73!~/,!sE4P!~/%@!}y3A!#m+=!sb/2Q9@!t++!$Lp$9BO3Q7hpB!#lj&X!uf4P!uf/UQ!sX$!#j9-!$L_$9C!#j92!'AD%!#j93!'=%%!#^e/9D!#j95U!#cY59E!#j9;!#ki$9F!#^a19G!#nV/!$M1$9H!#nV2U!t|5!s>$V!t|7I!#nV5W!t|7J!#nV;!$J`$9!$c}1S9L!#l:5!'Cy%S9M!#l78!$NH$9NO!#l7<!t=&O!uB5P!uB07!$Je3S9Q!#i`6rO2S9R!u43S!#p[G!#m8$9T!yH3\!yH:]!wJ7U!yH6^!wJ7V!yH<!#kS$9W!u<3X!wJ6!#mW%S9Y!wJ9!#m?$9Z!wJ>`!sI%[!uB5\!#gK6!sZ$!&~5$9]!uM5^!uM69]O2S9_!uF3`!$VO2!&lr'!#ir%9aO2S9b!#pw5!#:0+!#H3%cO!#pz9d!sP+!#j$89d!u[094!uI5!$Xo09!%+G1S9f!#pY/!t5$S9g!#pY2e!y\5!s>$!&bm$9!%1n1S9i!wC1!sR$g!y_7j!y_7!sU'O2S9!%C81S9l!#p_2!vC,!t\&mO2S9n!#pb5!#HY+!t'&!$VC;!&_2'2h!sP%pO2S9!$VC1S9r!yz3!sd%!&W0'2!&[X$9!%=r3S9t!z%7sO2S9!%gC29v!#pn5!te&wO2S9x!#pn8!tJ&yO!#pn<!&XC$9zO2S9{!uS3|!|O7!s]$k!s]%}!uL5~!uL7}O2S:0!uL2:1!#Zo@!#Zr6!s%'!#o`2MQ8J!#oG&!#o|AgO2S:2O3S:3!#o|_8Nf8!#oW,!#oo1!#oc37O2S:4!sY/S:5!s5/O!sC$!t//P!t/08!#p62!t`/!s@%!sg2!tG%8O2S:6!sq;S:7!tG4!sd/6O2S:8!sd;!tc1!#qiCg02K^S:9!#fw8XO6S::!#dm`xQ8VQ6@!#v\$;5S:;Q!$ZE/4Q8RO1S:!-,7$:=!sA,8!,2$%S:>!#lJ+!s;%S:?O3!#po'!tmA!#rDE!u7?:?Q78Q:>!t<K!#quq8[Q7?!#l?<!#ps=!#nRU8_Q8`!#p3z8a!s@<!#n9<c!s@<i!#oU\BO6S:@!#oUTCO6S:A!v:I!#n4D!#mTfDO6S:B!#mI&!s$/!#mUL!s+$!,vv$mi2r4__x!$\B$ri2s4__x!$\B$si2t4__x!sh%t!s+$!#VCM!s+$n!s+$o!s+$p!#9a]k!#O0$00!&<o'!#?7$Pf6f8O2f!&6`%X!#lF$Q1Xf9Q1Pf8f:O!#l/48O2S:CQ1If!,+U$S:DO2S:E!#n-+!$&H$:F!->X$6!#nw$!sP$G!#mb/Q:Cf@O!#n-2BQ16fCQ16fDQ16fE!t8$!#7l$H!sQ,6fF!t%&!u9$S:IfGO!#n-69O2S:JQ1If9!#n1&:K!sz%!sA$LQ:KfL!#>t-!s+V!#n=Br!s+$s!s+$t!s+$!#nOw!#@b$:!$_s&!&pm+!#lr,i!#nO-iO1Q:!$_s?i!s],O2S:NO1S:!$_s%:O!tE/!s$%S:P!#m9/iO!tj/3S:Q!t[5WO3S:R!#nO/!s]$UO3S:S!#nO/!su4T!t<5!s]$U!#nO2!s`12S:V!#Ke%!s5&W!#nR/i!#nR-!sa$!vo,S:X!#nR=jO3S:Y!sS%2S:Z!#nU+kO1!vj1[O2!wC$S:\!#nU1!w]$XQ:!,tP2:[Q:0O2S:]Q:!,t?%:V!#i+%!'#n%!sS$H!u,+PQ:!$_:6k!#nX,!y<&!#nX:k!vW1!xW,^!s1,_!#nU+:N!vL03S:`!#nU+:!$dU+!sC&a!#nU/!zM&3S:b!vj$!#KQ%h!t|$!#]4$hO1!#]W%!sD/2!s2,!x^/:!s0+!uA5fNfGfVfjfvp+02Ffyp+!'~1%Vp+02CO!#dW$!#o0~!#o0Su2H!$#2$u!#o1$!#bb&!#b2+!#b{%!#eT$A!#_z$9CQ9DQ9EQ9GQ9HQ9IQ9JQ9LQ9MQ9PQ9QQ!#Z<=9TQ9UQ9VQ9XQ9YQ9\Q9^Q9`Q9bQ9dQ9eQ9fQ9gQ9iQ9jQ9lQ9nQ9rQ9tQ9vQ9xQ9|Q9~Q!#M=?!#:E+!#l+2!#L';}!$<V-S:c!#L$/!s2/!$<9j!$/K$!$9Y,!#?n@!#IyD!#H2D!#FtT7!#Ft?!${d$!tDq!${F<!$9hV7?!#ExE7!#E]>7!#EB28`!#Cg[!#C1T!#BwGIf1f!$n?'!-r{$!#Bz,X!$x\%:d!#B'%7G!#A/$e!s3$Hf!#@N%f!#Aa%!$10'f;Q16f<!$1c$4O2S:gO!#Aa,=!#Aa%4!#Bw$hf>!#7`&if@!#@kW!#@MS!#@A$:PQ:QQ:RQ:SQ:TQ!#==$:a!s+$`Q!#uk6!#;r%jQ:_!u$%kO2Q:b!#8>-!#84+!#8&'HfNfV!#7~%O!%Id$!#7o~!#7oQ!#7i+n200212j!#q[%11000!s'$f2O1i2v2b!$r0$v!s+$j!s+$k!sk-qf0O1i2w1ri2x1ei2y1nn1!sy$12w!sy%12x1112yf2O1!sm-w!ss'!s+3O!%&8$R!tn'1!tk'0!tk'i2z1o!sS$zQ6Pg01<;S:l!{F$=!#Ef/!%n{$:m!#?D-!$,|&1K!#EZ%A!,MO%!#Ek'AO1!sl0!$pe$:nO2S:o!$&&&g02LB!sW&@O!t?-!#mg/!%]K2!s;$!%]K-!#ld-!t|$!#aw0!#ma5D!%K&M!u0&!%~C8!{F%!%Lw2E!s^-q!#s}5E!tsC!sL$F!%K&M!%J\$:!%~X863!tl/6H!vW26V!t[@6W!tTF6WO2S:s!tM3!#s5EJ!xL7K!xL:L!xLHM!xLN!%rf$:!&SC866!vW0I!vW3^!vWA`!vWG`O2S:u!tM98!tM0J!tM3gO2S:!%Ax>6h!tPGhO2S:w!{E9!}G$S!wi2!s;$TO!#q?8!#}?$:x!wl?!sO$V!%HMM!#{J$:y!vE9!&0W/6M!vE3n!wlAo!vBGoO2S:z!tM9!%a%/6!#}>26s!tMAt!tMGtO2S:{!tM25{Q!&+|0Z!&+|0Z!#R'$2O!%_@-!$2v~!$2vF3Q1Lp!#61$p+01W!$z\+K!#8W-!sJ'!#9I-@O1Q:m!$3&%M[S:|!#9b,:n!#3\/B!#3\6C!zq-:p!#3MCE!z_B!%]b/!|B-!#8L+!#8a2E!tO/!%{D?!sU$G!tOCU!zO9H!zO0V!tA,s!tA>4~!t:AX!t:3!#8&EK!wL7L!u{/t!wLDN!u{CZ!u{9I!u{0^!tA,u!}D?a!t:Ab!t:9J!t:0g!t:,w!t:?!&En@6j!yt9!#6{,!#781!$4S-!#6%/!#6~8W!vwC!&C`86M!uc0!%rc+!#5u/!uc4p!t:Aq!t:9N!t:0!%o#+:{!t:?u!t:Av!t:1!#WzZ:c!$lTlxQ78!$gx,:}!#U:p!#XfE!%T{+:~Q!%T`]!$iE0;0!#WZ~!#WZl:~!#WZ\;0!#WZ4:}!#WV~!%QUH!|8$f0O2S;1Q7FQ7I!s9&3O2S;!|M0!{u-!#U|_!%P'7!$=f$;!+>O%2!-@]+!#mY,Y!#o6-YO1Q;!+>O>2Y!s],O2S;4O1S;5O2Q1IQ;5!tE/!#Y4&!#mu,YO!tg/3!tU5!%P'2!sW$!%P'2!sl:F!sW1!%P',;4!#X\'!+Sg12P!sC&D!sC1!#Y;2!vW,!#ox,!tV12S;6!#jE%!+G9'!#ou'Y!#ou-Y!t?02S;7!#ou=Z!$_I$YO2S;8!#or+[O1!wN19O2!x#$S;:!#or1!xA$7Q!s>'1!#or&;9Q6vO2Q;8!#oo$;6!#oo%!+Ss%!sP$H!u#+PQ;3!#oo5[!#oo,!vD&!#oo:[!vN1!s$9!#o5/!zL&!%P$&!w70Q;3fKp+026fi!$T+~!$T+S!w++UQ:!$>Y%:oQ:nO!#}8'!sD$!#G<&!uH&!#Eu%!us-!sB$!~&-!%EQ$;;O!-a,-p!%Da/C!~>12N!z0&C!wg&!#\=$;<O!#Y3-!{u2<!z\+C!{u<C!{u7!uB2S;!xf'E!{u4C!{u/C!t?02S;>!{u>!,Qp$2CO2S;?!{u,E!zB+!sj&@O2Q;;O2S;A!{u2CO1Q;>Q!s>'!{u,@!zn,!$@2'!#[s%O2Q;?!|4&=!%QV+!|41C!|4&;!|46E!|4-C!|4AE!ve1!|6<:qp+01`!ye0!,Wh'!%M@&!ye-D!ye2!#]L$;BO!$u#,:!tO1!&%,$;C!sn0E!sn2!sK&DO3Q6T!#Rp%:!s?&!sI&!&de$;E!sn0H!sn2!%F<$;FO!':\6IO!$#~%;G!sA-E!sA+!sh$KO!':_5!s`'!s>-G!s>'!':_0!so1!#4?,!tY6!t>,S;H!}C0!$gU+!&?S%!#=&3!'+2$;I!to,O2!tl8!#=&&IO1Q;I!#=&>I!s],O2S;JO1S;K!zZ%;K!uK7!zv&!#Rz&!wB&LfY!ud3JO!'>u8J!u|+L!w<7J!w<:J!w<4!so1!tk&S;M!w?5!,DE92!,C,'2M!wW%N!t\3!,DH92!,DH3!sr2!tZ&O!vL2!&0G$;P!'Md+F!sX&!tn8!'+J0!vI4N!tk:N!tk4!',;3O2S;Q!vG0!t?$!',?0!t?4!,5s&S;R!tB3!,5v3!'-32O2S;S!v,2!$c5$;T!v,,Ep!',c3!tT4R!um:R!tQ4!&k31O2S;UO2!#X:/!&0K$;V!#X=2!#dV-!$b]/000S;W!#X@5!#dG5S;X!#Qz/!~&&!sU'O!%E`2;Y!#\{/!#ej$;Z!#\~2!%Pn-!$bK/!tj$!&6S1!sX$!%P_6;!&6S7!sU'!tj5!%Ty&9NO2S;^!tc,9O!t\,R!t\3_!t\07!#de3S;`!tU67t!tN5a!#]RG!%mS$;b!x>3]!vR/W!tt3c!x>6_!vR7d!x><_!vR7e!vR'ZO2S;f!vR-[!t\,_!t\3g!t\1!$ap,!$`h$;!#m63S;i!tg6;h!t`5j!#]#/!$a6$;k!#]&2d!vL-8!'D]2;l!#],5f!vL7m!tc09!&~o1S;!#f{'!$]O&!%,Q1O2S;o!vS-m!tc+!uW%9oO!$bp2;p!tk09!#]W3S;q!td1!#]Z1S;r!td,!#CT'!$`>$;sO2S;t!t`-w!t`3y!t`5u!t`1z!t`5v!t`1!#mH1S;wQ1!$J1-!$\P@`O2S;xO3!sE'!s<%]O2S;y!s4'\O2S;zO3S;{!$\q3!$7j2!&5R26{f4!$[j+4!$7t,;|O4!s7/!#_EE!#]CU!%F?/!&4j$4!&4m,;}O1S;~O1S<0O2S<1!#]k&<2!s~A<1!%AD1!$YA_5VQ8V!#`,,<3!suD!v&\!&5|'!#`tA4!%Cu2<4!tc~5!tcI5!tc0S<5O7S<6!tf,y!$U<ZQ!|B/7K!#>i$f1f!#G33f4O2S<7Q1If!-a_$S<8O2S<9Q<9!}I%!sH%:!~5/!s+2!$PS7!%yr'gO!#8t&h!#57'jO!#<\&hO1fufFp!,EH%2BO!%~k$!#W:~!#W:?i2{3_H!#4L${i2|3Hcq!s3$|f1f0O2n2!$3R$0001!$3a$!#4y%Ri2}2_!&V|$}!sRC!$G,$!#JR5!#J:1X!s8,!vc&!,k|%!#M53!#H+$<;!#Jh+!#M54J!#M5-JO1Q<;!#M5>J!s],O2O1S<!-VT%<<!tB/!s$'S<=!#KC9!sR$!,g23!%-7,!#OA$<>!uM6!$-j$<?!#KY+!uM5!,g5-!s3$<?!uM?K!s],O2S<@O1S<!+e8%<A!tE/!uN'BO2Q!#K}8!sR$O!uP4!$LE+!,^\+IQ59!#L%+!u;5N!u;/NO1Q59!u;?N!s],!wb%C!u8&C!tR,!u8,DO!#^90!,Yr'2!,Yr-5:!#LY+O2S<E!tr3!,Yc-!s3$5:!tr?O!s],O2S<FO1S<G!tu&G!tX,!ts'HO2Q!#L}$!tu'S!tu+Q!tu-6L!#Lz+!vf5R!tr/RO1Q6L!tr?R!s],!vf%!+X5%<!$,w&!,GV'S<JO2Q;VQ;WQ;XQ;YQ;ZQ;[Q;\Q;]Q;^Q;_Q;`Q!#Hy=;bQ;cQ;dQ;eQ;fQ;gQ;iQ;jQ;kQ;lQ;mQ;nQ;oQ;pQ;qQ;rQ;tQ;uQ;vQ;w!#p4+!#x#85H!$uP16z!$Pz/<K!s51LO4S<M!#@0B76!#uZC9!$i0B4O6S<N!#:bOQ!#rr,I!#6H$S<OQ1X!$KJ$f4!#9v?Q!#_3%U!#9X+O2!#9x6fPfFO!&82$!#ix~!#ixA012{!s+$3!#9&B!#9PLn21!sD'!$Hi,!sf%i2~3Hlr!s3$~!ss+0!#:EA!}H'!&+1+!$Cq$<P!}6,!#jU'!-;|%!sI'QO!$3#-!#W`,2PQ!sC%D!sC1!#jU2D!~[-!#jU'!#f21S<R!#g/%!#fA%!#jU,D!#jU-D!t?02S<S!#jU=!-Di$2DO2S<T!#jU+!/pZ$!sj-UO2Q;BO2S<!0==%!#jU'DO1Q<SQ!s>'1!#jU&<U!#jU5!&lI%O2Q<T!#jU$<R!&9n+O!#jU/!u>$PQ;B!#jU5F!#jU,!&:z1!#jU2F!ve1!s$;!xs0!&1c+!#np$<W!xs6E!tN&!sI&XO!$J#-!xs2X!wZ+E!xs<E!xs7!#k:2<Y!uM&G!xs4E!xs/E!t?02S<Z!xs>F!xs%EO2S<[!xs,G!w%+!sj&\O2Q;!yA$]!xs2EO1Q<ZQ!s>'!xs,\!xs6G!xs,[!xs&Y!&:C+!xs1E!xs&D!xs6G!xs-E!xsAG!ve1!xq:6!#=2/!&4v+!wA&^!xs6!-43%!'rR%<_!x<+H!xs5_!wZ+H!xs<H!xs7!-6y'!#kV%<`!uM&J!xs4H!xs/H!t?02S<a!xs>!-;+$2HO2S<b!xs,J!w%+!sj&cO2Q;FO2S<d!xs2HO1Q<aQ!s>'!xs,c!xs6!-6;+<b!xs&`!xs&H!xs3!-?[%;F!xs6J!xs-H!xsAJ!ve1!xs:!xR/;J!w_+I!x>4!sC%D!sC1!x>3I!x>7!#sW1S<e!tp&K!x>4I!x>/I!t?02S<f!x>>J!x>%IO2S<g!x>,K!vL+!sj&hO2Q;!sL$i!x>2IO1Q<fQ!s>'!x>,h!x>6!#sL'Q<g!x>&!&?w&I!x>3I!x>&I!x>6K!x>-I!x>AK!ve1!x<8;L!#LD'2NQ<@!w_+K!x>4!w&%!-+y%!#O`%!w6'L!xO<L!xO7!'|++!&@b$<j!u%&N!xO4L!xO/L!t?02S<k!xO>!-3R$2LO2S<l!xO,N!v]+!sj&m!vX,!ta/nO2S<o!xa2LO1Q<kQ!s>'!xa,m!xa6!-/{'Q<l!xa&j!%e?&!xa3!uP$PQ<n!xa6N!xa-L!xa256!xC6!w|5M!se&M!w|0M!w|<M!w|7!#RO02S<p!w|&O!w|4M!w|/M!t?02S<q!w|>N!w|%MO2S<r!w|,O!ux+!sj&s!w|2!ta&tO2S<u!w|2MO1Q<qQ!s>'!w|,s!w|6O!w|,r!w|&p!w|&M!w|3M!w|&t!w|6O!w|-M!w|38!wz5!#Kw,!yO$!}N,PQ<F!va+O!wz<P!wz7!+$`2<v!wz&R!wz4P!wz/P!t?+!#zD$<w!wz>!-+3$2PO2S<x!wz,R!uv+!sj&yO2Q5pO2S<z!wh2PO1Q<wQ!s>'!wh,y!wh&5?!wY%x!wY&v!wY&P!wY3!u/$PQ5p!wY6R!wY-P!wY26KO!|U7!w'3Q!w'7!++,2<{!w'&S!w'4Q!w'/!#Li+!'0#$<|!w'>R!w'%QO2S<}!w',S!uH+!sj&~O2Q6:O2S=0!w'2QO1Q<|Q!s>'!w',~!w''@!w'%}!w'&{!w'&Q!w'3!u/$PQ6:!w'6S!w'-Q!w'2:vO!{\=!zP$f0!w:5S!w:7!'C{2=!%/Q&V!w:4T!w:/T!w:+!%c}$=2!w:>!,|Z$2TO2S=3!w:,V!uW+!sj&4O2Q:yO2S=5!w:2TO1Q=2Q!s>'!w:+=4Q5tO2Q=3!w2%=1!w2&T!w23!u#$PQ:y!w26V!w2-T!w226l!w22!%t:-!$&F-!'V5$!$&C1!,n0%!#x&,!s>%!$Ey%!#Yv-!$&O5Z!$q{MZ!sx2125!%v%/!$%,F^!u92!$#y+!u91!s>$`!u9C!sL$a!$p]M!&O`5!$%0&]!tf/;!'945!$$k'!$#s$=6!tjA!sW-!%`{$=!+=FF=7!tn:!y]%e!v]2!s;$f!v]-9!'ht?!sU$h!$o?M!%^<$=!+>~89o!tZ/9p!tS,u!v7A!#`o5O2S=9!v>G9!x-;y!t[0z!t[+!%^O/!wl:!tT$l!tT%:!tTG:O2S=;!tW21!'czWX!#y9/!#eO@Q17Q2lQ!'vx0f0!}V&jO1fFO!&v;$!#w:~!#w:@303_H2pB0130i313Hc1!s3$1!#w:C323_!%>z$32!#e7G{!#e]n0!#e]5!#6g/!$K[$<P!$HJ5EO!$@f8!#^20!sE/D!s]:G!s>'3WO3Q;CO!#@q-!t@3!t$1!#`i%IQ;D!#^o-!t'8!#q'&EO1Q;!,Sm9<XO1S=!#y>%=<!t=-!#BY5U!t+&F!#4:'!s5'!#3V/!#Yp$==O2O2fU!uK3F!ve:!#d#+H!ve7F!ve:F!$A^3!so12!v{;!-x19!$Nm1!tV4!-x192!-x1';E!vS9H!vS1HO1Q;FO2O2S=>f0Q;GQ;MQ16Q;NQ;O!sc3L!sc1LO1Q<n!sc%?!$EF1!#{N2;Q!s|$RQ;S!s|3P!s|1PO1Q5p!s|%@!s|,!#G8&!um%;U!up3!-Ep3!'uE2!tE3T!tE1TO1Q:y!tE%A!tE,G!sf&!t&2!'KA1!#?^/!&#%$=B!#?a2!#At5!s>$!#At5S=C!#?d5!#Aw5S=D!#?g;!#Az5S=E!#Cl/!$c4$=F!#Co2ZO!#Co8[!ty7G!#Cr5\!ty7H!#Cu;\!ty7I!ty&7uO2S=J!tr,7!$>`2!#A7-!':h'!ts1K!#Ah;!%m#$=L!t~5M!#<}6L!tw5N!#EeG!&$d$=O!y,3a!y,:b!w27P!y,6c!w27Q!y,<c!w27R!ty&=6O2S=S!tr,=7!w2>!&H&$=T!tv5U!w5<!%}f$=V!u%5W!w57V!tz5!&,L,!#OC$!%}1+!$E%$=YO2S=!$OI-!sP'!#D6+!#ED%[!uT5!sP%!%Gf+i!yg9!&,a3!s^%!,M|'!#E@&!&,h4=!&,h6=]O2S=!&,h2=`!#Ha/!%Is$=a!#Hd2j!yY-:M!tx3b!tx1!sX$l!yJ7c!yJ7!sU'O2S=d!tm3e!$K32!%b51O2S=f!wN1:!vD1!/aj%!wK4:p!%]7/m!wK9!$O<3!s^%l!s^+!,IG$=!$OC4=!$OC6=!$OC4=j!$L$5!t\&S=!$OK-!sF-!tD&l!|I9!sI$!,>9%S=!'_C1S=n!|I7Jp+030!s}%!%<T3S=!'$V6=oO2S=!$NH2=r!$2RB!&#`&!$2W&<K!%'c-O!&q;g!0v`%2S=sQ!'W9/=t!$J@_!$H]$=s!su+u!su+!$33]Xf0f!t{$vQ1If2!s2%w!$36BS=xf0!#?[2nO!#?[/nO!#F2/!xP'y!{y%:!sI+!sC'fYfG!$3b~!$3bH!%Tn1~pB0130!#Li&1!$2S9p!#N'~!#N';!#In7!}8$!#IV+X!s8,!w;&!$2K'1IQ==!#Ir+O2!#Io7!#LQ&FO1Q==!$>V>F!s],O2O1S=zO!#Lb$z!td-!#Lb2!#JM2!sO$!#J5'!$&@%!$F^0!#zE$={!#JM+!u15!/Aj-!s3$=!-U+>2G!s],!u1%!-U+%=|!tB/!u/+!#Jm$HQ<=!ts$>Q<BQ!#JD$!w5'!&Lh+!#op$<D!sP$EQ<HQ!#Ip$IQ6:!#j&-Q<J!#Im7!u;'SO1Q:!-_7>2S!s],!u;%!0C]%=}!tc&!&Iy%Q!#Iz8!t7'UO1Q6m!t7?V!s]&V!t7'~!t7&~!t7&!$g6%Q!%[o$!t$+W!~p1!#Hp%>0O!1%E:p!#I`+O!%]@$iQ!%IE'WO1Q>0Q=BQ=CQ=DQ=EQ=FQ=GQ=HQ=IQ=JQ=KQ=MQ!#FA==OQ=PQ=QQ=RQ=SQ=UQ=WQ=XQ=ZQ=\Q=^Q=`Q=aQ=bQ=cQ=eQ=fQ=gQ=iQ=jQ=kQ=nQ=pQ=rQ!#]HW!%=T,:}!#]HF;!&S`$!+UL$>1!#7B-f0Q=yf`O!#]K~!#]KE!s+$!%,s,Gp!%Do'6!#6G$i334Hlow!s4$3!$B&B!#6U10!#6U~!#6U+!$D9=3Q!$CD%!#;=,!#[d%X!s5,!#[Q$!#@&%!#]},A!|N&DO1Q1Cp+02!sX&2!#XS4!$BR+!$>;1!#Pc$!sE$E!sE7F!sE+F!sE7G!sE+G!sE7!$A^+H!sE-!+3@,!$Dr+!#6v%!s^%!%TD&!sE$L!sE-!t4,!#8I-O!1B18!sR&!1B4$p+02!tS$FO2S>!sq-!1B@&p!$7o+!#]W,Q!#vJ1!$C&%S>3!1BI4!sw'>3!w$5E!1BO4!tN+!&`4'!#_U-2!ta/!s?'!'VP3!wP2!su$K!#a|,!v[%!#`n$>4!wb5E!ug&H!tH+!1Bj0p!#>&/!#c@+!1Bp&>4!#=<,3S>5O!1Bv4!t6+!uh,l!s~+=!t%,!yy-2S>6!wB/>6!1C,@!,Ds%!u<$!v#&!'\,$!x}7>2!w}9!#@I+!x+7!xn-!x49F!sE7!w\,G!sE7!wJ,H!sE-!|--!sB$!#@|+Q>!&w>1!uV3!x1$!{R$Ip!|D$2S>7!ue5!$/5+G!ue7F!ue+G!ue7F!ue+G!ue7F!ue+G!ue7F!ue+G!ue4!#EI+I!~m7!sE$L!sE+S>8!t7/S>9!v91!y&$!st%!sK%3S>:!#@:%!vO'H!vO+K!s~%!y36!$@e+J!vL7I!vL+J!vL7I!vL+J!vL7I!vL+J!vL7I!vL+J!vL4!$C,+L!vL7I!vL+!$<W$>;!t7/S><!y_7!%4v/!s0$K!uj7!$EN+K!uj7J!uj+K!uj7!$I&+K!uj7J!uj+K!uj4!$GJ+M!uj7J!uj+!$:E$>=!t7/S>>!y64N!sS$!sI%3S>?!#je1!$A$+M!u~7M!u~+N!u~7M!u~+N!u~7M!u~+N!u~7M!u~+N!u~4!#mK+P!u~7M!u~+!$8I$>@!t7/S>A!xh8!u?'!s0&O!uI7N!uI+O!uI7!$Cd+O!uI7N!uI+O!uI4!%84+Q!uI7N!uI+!$6g$>B!t7/S>C!xG2!&t^$!sG%3S>D!#q+1P!u]+Q!u]7Q!u]+R!u]7Q!u]+R!u]7Q!u]+R!u]4!$:K+T!u]7Q!u]+!$52$>E!t7/S>F!w~6!tv'!s0&S!u$7!$>K+S!u$7R!u$+S!u$4!%9~+U!u$7R!u$+!%8@$>G!t7/S>H!w]0V!sO$!sE%3S>If!$r30T!u<+U!u<7U!u<+V!u<7U!u<+V!u<4!+@x+X!u<7U!u<+!'bE$>J!t7/S>K!w<4!sD'!s0&W!t_7V!t_+W!t_4!#uo+Y!t_7V!t_+!#R7%L!t7/S>M!vs-Z!sM$!sC%3S>N!#T?1X!ts+Y!ts7Y!ts+Z!ts4!%Vx+\!ts7Y!ts+!%:X$>!$sx&!sp$S>P!vR2!t4'!s0&[!t>4!+%:+]!t>7Z!t>+!#t:$>Q!t>&!sp$S>R!v1+^!sK$!sA%3S>S!v1,H!t}&!s0&]!tR4!'e`+`!tR7]!tR+!sE&!tO$^!tO%T!#WN%A!#?<%ap+02_O2Q!0#Z%!#]S&bO!#9N&_O1f0!$A47!-oh$2_O2S>U!1H93!sb&!#X+&Ep!&x@'>VO2!uS&_!uS+6!uV,!'cb+!%=#$>W!v90!s{-!sK/XO3O2S>!%M?$X!u=/:!tI-Z!tt,2!zE$G!sC'1S>[O!tw/!zF-2PQ!sC%D!sC1!$E`2!t3&\!sC'P!s>,!t{1]!#K&%!s5&^Q!$Ef-_O1Q2;f0!t=-2S>_!$E^%>U!$E?+!uU$G!sK-`O2Q>XO2S>a!tq%!$E?'_O1Q>_Q!s>'1!$E?&>`!vk&89O2S>bO2Q>UO2S>cQ2UQ>]!#M7%!%B^%!s^$!wL,PQ>X!$EM5b!vm%d!tj/!$EP,!t>%9aO2S>e!#4e$S>fO2S>!&By'!s$/!#^H&!%3y$!yn,7!zo3f0!{;&bp!{c$2S>hQ!zX3f0Q!z>7!yN%!y51!st0!uB-3S>iO1S>j!yC=!sF$k!#SX&!y#%!xT8Q>hf0O2S>lQ!wy9!s>&!v9GE!v9=!vV&`O1Q!v2&S>mQ!}g5`!|j'!tc%n!vGG>j!#V80>k!ss,!uH&l!z1'P!#Wq'!{`&o!{o/!v>%f0!v6%!sl-2S>p!v>-f0Q!s6-1IQ!zk&o!zk2>f!vS7!vU3G!vU1!v6A!w+&!'qR&>q!y_Tf0O3S>rO!sq/!yT2r!ww/!#3q9!v5&sQ!#3q1!'rP1S>t!#3q0uQ!zC/!y#$p!#3`8!xq%v!#3X'w!z]2!sb&!s>'!#3X+vQ!#3M'!w]$t!w]/S>x!#3MA>df0!#36/!#3'&!x;G!s{,!x;4>q!zf%@!s?$!#9J%f0Q!#90$Q!~]H!wV$S>y!x+?y!x+5!wm%!wBN!t=-2S>z!wJ+{!wJ:{!wJ3z!wJ-!w8&f0!w05!t6/!w8S!+qk'!'zQ+!$4o%!#@:,!sB4X!s5,!sI,O2S>|!s`%>W!wM'!#4m&!'W_+!sZ$!w[$c!s5%2S>}!#@%7b!#@%$`O2S>~!#@%7a!~02!'|5'H!s4'!#?~3!|i,!$T:$?!#C90!sx-!sK/1!%ru3!'U]+!xN%?2!z56!uX%!wf&!t]$S?3O!t|/!z51!sC%D!sC1!#3;2!wJ&!#380!'~&2?4!#38%!'_\'!zq+a!#:R%}!t8-2S?5!{''~!{',c!{'+!sK&6O2Q?!s0$7!{'2aO1Q?5Q!s>'!{'+?6!#@%&;!wa$>~!#3W$?4!#3W%!#7+%!#3T+!uA$PQ?1!#?{5c!$^J,aO!#?x7c!{\?O2f0Q?!,Gl0!#:T$!$=\1c!{O+!$<\0!'=:%!$,A-!$=Y5e!$\FMe!sx2!$ZV,E!t@+!$CW2!'=B5!s>$!$<|$?!,VH?!sO$g!$`KMg!tp<=T!ti/=VO!$?B<!-n='!tg=!sT-!$=e$?!$ZuF?!$Zu5!$CEEk!xd7l!xd:m!xdHn!xdNn!xd=!u}-!$9o$?:!tx0!sF-o!sF%;!w>=!$41$!w>K3!-Vb$?<!w>G<!u7=1lp+03!-Hb'3!-O|$?=!u>2!sM%!-CV'33!sM%>O!$CK834!sP+4!uL%S??!uOA!s^%5!s^+!-I_$?@!uVG@!uV;!tP,!$C?1!t,%!u21!s>$!-EK$?A!t{?!sO$7!$e7L37!s{%B!wK<:!vR1!-E\%!$CE4!v>-7!sJ&1!$CE53!-BB'38!ykG!s[%7!s[+!-BC$?C!wBGC!|'A!tS,S?D!|'6!t>,O!$C9;3!-=|%S?E!|'E!sW$!2M5$?F!u7GFO2S?G!u:1!&@#:!s%>Q17!s%?!%i]2!%i0$iO2S?H!s:1hO2S?I!s:&:!%io'L!s/'!+9;'aO2S?J!$#^$O3!%ipC!s+::6f:!%PW,?K!s5/f3!sL'4f:!%QP&GQ17f:O2S?L!sa1MO4!'H?38N!sv0!s2-!'G_,8P!t++!t=&8!t=29O2S?!sq0S?O!sv3!$GHa!+6P$!%fh,!$G5A!$GLV5!&M:0?P!t4,!&I%9A!$IMG0Q;~O1S?QO2S?RQ78Q!+-''O7O8!%lk`!+<m-4Q;}O1S?SO1S?!#nQ$?UQ8VQ?R!vVK!$KlG<!$H_$?VQ!+=i'24!+7F$?WO2S?X!t=J!'$MQ!+6?;!'FC<!uG@!u7&x!t|+!sjW!w#$!,l#$3!us$!%mw&Q8b!&OZB!'Go<!zhF!',?'S?ZQ8iO!'G#H!+?n~!+?n2!+6c$!%tH+?[Q:@!v+=:!'Lp;:B!tN<!%^F8EO6S?!'NC;8_!s^;FO6S?]O!'N&y!tC:GO6S?^!s[RHO6S?_!s[RIO6S?!+?mRJO6S?aQ?!'O>ZKO6S?b!xcU!#8^@gQ5TQ!#3o,!tJ9LO6S?c!x<K!,5-C!%yWGUQ17Q;}O2S?d!{`+e!t$C!%z#,?[O!'PI5!'PKZ!s+$!%b`$s!s+$ti344__x!sX$34i355__x!+>L$3!+?G$!'PP_i365__p1!%#h$6i37!s5$3!s5$7i38!s5$4!s5$8i39!s5$!tF$39i3:!s5$!$Ij$:i3;!s5$7!s5$;!#D$t1If7!-tg$X!$]X%?f!'5:%Xf8f4!#Gf+!#dQ%;f8O3S?gQ?g!#^Q$!+?U'!#\n%f<!$yx0f=!'KA$?hf!$1?'!'Q6&!'Qi$;O2fC!s?+Q1!#]?'f<O2S?iQ1If!1P$&S?j!#_p%8tfF!sp%GQ16fHQ16f!,1,2:O2S?kfJ!tF'O!'R[&LQ16fMQ16fNQ16fO!u~%!%GO,Q16fP!s~'Q1If9f<O2fQ!sF+:EQ1If:f<!u'4;O2S?lQ1If;!&$q$?mO2S?n!s8$!uI%o!#JF-!s+\!'RlS34!s+$5!s8$!'Rx_!sn$6!s+$7!s+$8!s+$!t^$3:!s+$;f0!#br+1G!#M`%!$Wx'!s3$!#Q=-!#M+%p!$Y4=39!so,O2S?qO1S?rO2Q1IQ?r!sn/!x1%!tI%F!t<+!sF+3!te5!&br1!sW%UO!&br/!sl;F!sW1!#e$/!sZ22S?s!#VL%!2vw'!#e$&!sQ$!%Dj&!s^%D!ud-t!%Dj<3:O3!sP%2S?u!#eN'3;!#ck&!sj'vO2Q?pO2S?wO3S?x!#eQ-!t@$?tQ?!#qz2?vQ?GO2Q?u!#eI%s!#eI$!#Rx+!#eI%!u&%PQ?!%L~5!ue$!t\0!#eI3!#Y^';!vQ1!s$/S?y!xJ-2PQ?q!vF03!#jY+!s@%E!s@-X!v5/:!tW-!#l#+!u{%!2|7&IQ?p!t'&!3-F&!yP08!{7/8!s`%2S?z!{$=8!s`,O2O1S?!2+u%?{!uh5!yu08!z93!#nG%!s?22!zn08!zn>8!zn+!#Vn$!y=/|!uV-!uu+!t>/!|F+!|;-!{T,!x3+?p!w87fGfdfOf[fmp+!13v$2Vp!0xJ&cp+!/cW$2SOVpB!$_y~!$_yN!w6+2!+'B+!%G:$?}!#ry2!+Mk2?~Q99O2S@!#5g$X!sC,!sW,O2S@1Q9=O2S@!y}%!#uH&f!w+'!+$K$C!s:$!s5%2S@3!#uH7eO3S@4!t%%2S@5!#uK7!su$!}/%!#m7+O!#uK&d!#uK6!uP,f!|G3!su$9hO3S@6O!#u90f!u_1!tY,!#u6'!uF%!#qF%!tH$S@7O!tg/!#u60!sC%D!sC1!#u62!we%@8!#771!++23@9!#u9%!s5&:!#7:-!sT$2;Q@3!t>-2S@!&f}$=Q@5!#u<+!u^$G!sK-<O2Q9hO2S@=O!#u<0dO1Q@;Q!s>'!#6i'@<!#b?42!/gX'S@>Q@5!#7'$@9!#uN%!%1-%!#7''!uV%PQ9h!#uN5f!#uN,!&PG%!#7'9!+-U,!/i$+!tR$?O2!s$7S@@p+02!yG1!w24AQ@6O2S@B!sM0!+0;2@!&h[0eO1Q9kO3S@D!|%0h!xt+f!|%+h!s5%2S@E!|%8g!#~K$eO2S@F!{~8fO1Q?8!{o+f!{o7!u#,h!{o4fO1Q=8!#~#3!'SJ+e!{l:!u1%!wd&!tE$S@GO!#w9-!{l2G!uv/!{l:f!t;+!{i-!+3y2@H!xc&!uD&!{f-f!{f&E!t8-2S@I!{f'F!{f,h!yq+!sK&JO2Q=8O2S@K!{f2fO1Q@IQ!s>'!{f,!2n2&9w!{;$@F!{T&H!{T&e!{T3!uA$PQ=8!{T6h!{T-f!{T8=[!{39!{;,Lf!&oS,!+6k2@M!xh0!uw$!#FQ+!%7Q%@NO3S@Og018JS@P!z},k!x,+i!z}+k!s5%2S@QQ1{Q!'oI$hO2S@RO4S@S!zn6iO!#7n0!'n`'H!s4'3S@T!{$3!%:Q+!'qP$@UQ:bO2S@V!zt0k!zt+h!zt:!u$%!w+&!t<&WO!t[/!zt2W!um/!sC%:j!s+$!'r{7@Q!sT-2S@!'rt&@RQ!'r9+@Y!yw2iO1Q@XQ!s>'!yw%:]Q@!,RB%!'r-'h!vL&!'pv+!xj,ZO2S@[O2S@\!w8$!$|T+=d!s[$23!vE&mO1f!/1#8!/gK$2jO2!+]U+!sM6mO3S@]!w8%2!vH$!t%'oO1f3f!,A>&i!$6w$1{Q!sT%lO2S@^!#9'0!wu$!%<I$@!'`\$@`f_O6!sz,nO1f2Q@`O3Q6O!|G6oO1O1S@a!+o,$!|B+=mO2S@b!u78n!u^%!sH$cO!$7^&@bQ!s4%XQ@cQ@bO!#T1&!&#T530!tD%d!+%S$!tD,qO2S@e!tD8oO3S@f!tN%2S@!'C^%@gQ@eO2Q2B!t$&1!z1+o!|x'3!sf&2f5O4!~B%!t`51O1O1f5O!#;m7!#wv'!/WC'S@h!#N\7!/\d$2oO2S@i!+Ui$^f6f5f0O3i3<4HoldpB013<!-+5&@iQ@hO2g02NBS@jQ29!u+&2!sv$f6O3S@!}R$!}b%UQ2NQ@kO1S@l!#8=+!#Sd,!$%p$@m!}8$!sN$n!sN,PQ@n!sT&@l!wi%D!wW'2!31{$N\S@oQ2;!tU0O2Q!sm$!tB%!%,]5!#3'&33!vF$f7O!/Ip'!#:H-3Z!sM&4!t&$!wL$P!s90f8O3O1f1O2!sh%!#XR,!#@&'p+02]f=!vw$!+X0/!%;E%@p!$0u1!x#%!$0u4!vK'!+HQ2@r!$0{433!%Fp5@s!$0~:!$,q%@!']c1S@u!$6j-!tO'v!$6m1!sd%Q!$6m3!$+s$S@!'L:1S@x!u#1!sR$5!u#7y!u#7!sU'O2S@!'YO1S@{!$3,4!uS'|O2S@}!$307!tx'~O!$30<!t@%A0O2SA!-Gb1SA2!$39;!$/B$A!-Xq3SA4!uS6A3O2SA!+QX2A6!$7ZF!#S+%A7!yf3:!yf:!#[?$A!$;T1SA9!yf6<!we6A:!yf<!+E5$A!%l61SA<!we6!sR&=O2SA>!we9!/Ap$A?!we>!3V&$A@O2SA!$3O1SAB!we<!%Hf$A!$1+3SA!%\X6ACO2SAE!uL3F!$5Q/!-`r2!s;$A!wJ5!s>$!-tw$AG!$0r>!sO$C!$5QM!'9=$AH!$3&:!uq%!'pF'!tS%!$5Q7AO!sz2IO!$5T9B!sP+!&O4$AJO!$5WG!'<g'3!%,K$AK!u]FAKO2SAL!uV;!#;I'!tY&M!$5Z:!tA&!+ch9!sI$!&Rv$AOO2SAP!uGA!sZ+!&IB$AQ!u@GQO2SA!+cw1Q1!#ow3!+/D>8P!&],/ASf!%R;23!$420!s<&5Q:8O4f6!$2,m=sQ78g01R4SATQ17Q!+Q6%VQ5SO3SAUQ75O3SA!$1C'AW!$-ye?SO2SAXQ5T!$18+SAY!$/{h!&xo'1?O1O1SAZO1SA[O1SA\O2SA]!tE0!%CG+9!tBUAV!%T~/O6SA^!#yYdQ!yd51Xf!&1i$Pf0!#Dr+SA_f!~g$SA`Q:gQ:FQ!#EU&f3!sM/af4O2f5O2!+-;'!s+8!#rgCf!&u4%3D!#O5&3!%6''3GO!#L$73!&VG$3EO2QAR!#G=/GO1O1fKO2fEfRfSO!,u6$!#e~~!#e~?!3MC'p!#Aq$f6!uF81!uF%0O2SAbO3O1eO5O3i3=4Hne!%G<$=!%EZ>212zi3>2HupB213>!sX$>i3?2Hi!s2$?!xu$2Q@SeQ@PQ@TQ@[p+02GQ@jQ@VQ@Z!s=$UQ:bf7f0O4O3O4O4i3@4Hu!%H@%@!sj$}!%HF11!&cpC!#e:+!#bZ$Ac!#TY0Bp!#e812SAdO!#e8<!sC%!#e80!#dy$!#dN8!t/&!s[02SAe!#tb+!#h^$dO2SAfQ!#dI+Ag!#dI5AeQ!s>'1IQ1=Q@>QAf!#d#1!#h~&!#bo4SAh!v;0!&}j+!#kW$Ai!v;6e!v;&!sI&!&~2+e!v;5j!u^+e!#__;!#`t+!#__,!#co2Ak!#__%!0CJ'!vw+e!vw/e!t?02SAl!#x[<2f!#ci+Am!#`,+!u|$!uY/nO2Q9kO2SA!&PH2eO1QAlQA!&PH2A!#P5&;s!wA$Am!wZ%Ak!#`,:!u/$PQ9k!#Vd5g!#`,,!vL&!#`,2Y!xI3!xO'pQ!#`$$!xQ'!+Jf+!vw&q!xQ6h!t;&!#c{$A!$pE+h!xQ5!$pE+h!xQ<h!xQ7!&7z2A!#~-%!%p\&!xQ-h!xQ/h!t?02SA!#~-=2!0M\$2!|O$!#~-+!%of$!uY/vO2Q@NO2SA!$q#2hO1QAtQA!#~'2AvQ9{O2QA!#~'%As!#^g1!xI+!u#$PQ@N!xI6j!xI-h!xI2=_!xA9xQ6RQ16Q@SQ@\O2SAy!$^g/!#a5$Az!$^j2!%tS-!#M0,!%s/&!#Kf0{!#N04!%tb7A|!#N0:!%s`&!#K_0}!#Tm-!#e$%A~!#Tm1!$`e6!s>$!$`e5SB!$d\6!$`h5SB1!#Tj:!$`E%B!t|3B!#Xl&@_O2SB4!$`b8!tc&!t}0?:!tv55!tv0?!-}R3SB6!to6?;!vc4B7!#T'G!#Xj$B8!#T'23!xv9!#Vp%B!-n~1SB:!#T'5!#Xj6B;!#T';5!xy6B!#T$&A0O2SB=!tu,A3O!#S\<!$_'$B>O2SB!$b&1SB@!#S\;!$\j$BA!u+5B!u+6BA!t}5C!#SY/!#X$$BD!#S\2!#X$-?!+0f1SBE!#SM5!#Wn6BF!#SP;!#WB$B!$]@1SBH!#SS2!$5e1O2SBI!#SV5!/sG'!t$%O!#SS9!$30+!/qv'!uQ1J!#SS8<!s^+!#X]$B!#SS3SBL!wH7K!wH5M!#SV5!#Y~$BNO2SBO!#SY8!tG&PO!#SY<?!v@'Q!uM3R!#SY;!/=7$BS!uF5T!uF7SO2SB!+4S1SBV!$DyA!+\1Ez!-YN/BW!s51Xf!s[8!#T4+{O4SBY!+\`:O4SBZ!#T-B8[!#R6i0QAZO1SB[O1SB\O2SB]Q!,mu/B^!$VtC\!$SOp7!+%|<:!s@<!+'Y>!+[YE!+'d;8\!,nB'!u\+7@O!+[W~!z]A<OQ1If3f!{p$_Q7!+v2%f6Q!-U31!-T}0:Q!+[D$!,e2%f=!}&/!s+2!+'M[!+sZ9!}n'!08^%!~|%!#FP+!$<_$>!$?U->O1QB!08^>3>!s],O2O1SB!08^%Ba!tB/!s$%SBb!t9'F!t+'!sK,3SBc!tX5WO3SB!-;='!u,'!'hD$Be!s>'E!su8f!t<5!s]$!1%L%3!0+S'!sa1fKfL!'N=$O!'~L~!'~LFO!%4i$}!s+$!';T21!&TO?1!#W?-i3A3Hl!s{$3Ai3B4Hle'pB013Bf0O1Q?2!%5s+!$?b1Q1@Q?}!#M[+d!vS'!%=6%Bh!sJ&~Q@1QAcf0Q@AQ6RQAi!$+}&!wK,!#OQ$!&PA5!#RR0!sE/D!s]:!#Ox&!$Ml$@!&UX;!t$6!#U1%IQ9k!#S7-!t'8!&%R&!$8m%!{p8AjO1SBi!{_&i!t=-!#L&,Q7hfu!tk3f!v,:!$6:0!v,4f!v,:fO!&OR2!$7'1!vC;!0uI9!$4:1!tV4!0uI92!0uI'@M!us,0!+gI%!t-/!&B&0!t-4!0m^92!0m^3!&Bs4!u\2!#N1&!sK&m!#3#$j!t?3!0fQ92!0fQ3!&Ce6SBk!u^%!tB/m!sN+o!tB%l!tB3!0_`92!0_`3!&<=0!uY4D!t3&!ss8!0Xp32!0XI'!$,q&!u20D!s?&!ss73!0Qo3!%/d,!%-k%!sY3!0Lo3!%/p,!%,_$!tL/G!s=&!sY2!%'Z1!%C=-!sB-!$Su/!%\Q%!sE%L!sE-!t1$7!z3$7hfH!so,7!so+!#L>$A7QA9QA:Q!#{u+Ep!$Rg'!$&Z1!0<@-!#Sk,!#JW&!#=v-!#Th43>!%:FL!#IP&!+N[2A>QABQADQAF!#S/G!+Xo63CO!#S+8D!u<C!sL$E!%8hL!#xA%B!0=s9!#Qz,!sO&o!%8k9!#xg%BpO!#SD<!#xV$BqO2SBrO2SBs!u?=!s]-!&'q$B!+`-FBtO2SBu!uC;!$WY$!%yZ'3!%|a$Bv!%8w7!%w='3!'CH$B!&[~5!sP%!':s'3!'>Z$BxO2SB!+UO?!sa'!'9l'3!%zo$Bz!u\GzO2SB{!u\9!tV,!#Ut2L!yk5!s>$!%yM$B|!t~?!sO$N!$&RM!':P$B!0<$;!xI%!vX,!tS&~!$&U7!vD,!s}%C!0<65!sP%M!sP+!'6{$C!|>B!s^'!%wO'3!%yS$C!0<DFC2O2SC3!|I?!tY/4!$&U:!tA&5O!#Uz<!%xn$C6O2SC!/P8E!sZ$!'6\$C!/bhFC8O2SC!/bh1!#Ut]!#U_$!#UD1BYO4SC:!-G{nVQ78!%2:,!$8k$C;!#T`&C<!#Ur_C;!#UW0C=!#U5~!#U5eC=!#U5\C<!#U54!#YiD!#UW~!#UWC1X!08V%B_!#UQ%5!#UV3If4f!}]$>!#Ej,f9Q16!${R$4O2SC?!,Mq$O2SC@Q7G!#Ui~!#Ui4!}]&A!#Cy%!'F7'!#Bh-!'oJ-!s3$CA!#Ui>O!s],O2SCBO1SCCO2SCDQ1IQCC!tH/!v3'!t<%F!t/'!sH,3!tX5WO3SCE!#F$/!+?/'CF!#HL-!sr;F!sZ1!-n5%3!&U''3P!s^/f^fGp+01EfI!+U4~!+U4Ri3C5Hcon!$O<$C!$'t$!#Ft07O!#Ft&!5#G&p!#Gc%!$U}'K!$s_,!sQ%!$r@%!-4Y,G!sh'3!|#$if0Q?zfg!+wZ'?z!sJ&9!t$/!s\'!sq+!yZ,!s<$!zC-!#i@$CHO2!$W&/3Wf4!t3+!$}j/BGO2SCI!xz$g02P6SCJ!su0Q27!#Ff/!$GD$CK!#Fi2!#I#5:!t`-L!#j21CM!#Fo5!#I,5SCN!#Fr;!#I0$CO!#j-1CP!#J}/!tO&Q!#K$2>O!#K$8!$7s$C!+Af2CS!#K-5!0>,5SCT!#K1;!#al$C!#l/2CV!#ts&@O2SCW!#ts,C!#HU=!st&XO2SCY!t|3Z!#HU;!/]+$C[!u/5!+EM6C[O2SC]!u$3^!#M&G!$E>$C_!yB3E!yB:!#KB$C`!uC3a!yB6!+}b5SCb!yB<!#Kz$Cc!u?3d!u#&BqO2SCe!tx,B!-pw=!#K7%CfO2SC!0/S1SCh!wA<!#KG$C!+zF3SC!,{36CiO2SC!,{+2C!,{+&BxO2SCm!u$-z!#LG:M!#Hm1CnO2SC!0%G1SCp!#Gz3!sd$N!#I+2!0:w3SCr!u67!vq$!,9y1SCt!#LP/!t_&u!#LS2NO!#LS8!#;Q%!,6c1SCw!u21!#H^&!tx5!-u+6!#I5/!,5&1SCz!u#&C!sE${!tx,C!#{/;!#;t+!#Ig%|O2SC!0EN1SC~!w74!#;z4O2SD!/ag3SD!$,]6D0O2SD!#{82D!$,V&C6O2SD!$,V,C8!#Kp=!'Vm$D5O2SD!0`|1SD7!{I7!s]$!%T5$D!#Ks3SD9!u$78O2SD!0,}1SD;!#K[4!#K-$!#K++!#Jm?!+~<$!0Wt$!t]$<!#Iq&D=!#F^:Q4jf!$De$:SD!#@'$!%-C~!%-CFCKQCMQCNQCPQCQQCSQCTQCVQCWQCZQC\Q!#7,=C_QCaQCbQCdQCeQChQCjQClQCmQCpQCrQCtQCuQCwQCxQCzQC{QC~QD1QD3QD4QD7QD9QD;!#Hv%!&kzT!0-y-Z!0-9ID?!t=&6DQ5e!y%-!0,r&D!&rn%!$=n'!z1,!s2,!#i1$!,<Q~!,<QR5Q1IQC!3[B%!#;f-!#Aj$!#;c1!0xz-!#@j/!#a[8?!#a[M!#@i$DA!|~1!#Ad/!0xP6!s^%!ta'!/qBC3!0xAM!#?t$!t^8AC!tW/CX!tP,]!tP?!#<],!$a{$D!0gPFDBO2SD!0gP2!#@rFE!x27F!vO/c!x2D!0tyM!#dt$!vO8Bt!vO0f!tP,k!vOJ!#c}$DD!vOGDO2SDE!tW9z!tW0!,:0+Cs!tWA!#?V$!#<'+!#>'$D!%pIFDFO2SDG!{@9!#?8,!#?M1O!wo/!,=9C3!0s'M!#>8%D!$h<8C2!vA0|!tS+D!#cmG!&Y_'!#==&!02eFD!02e:C!,R5/D!#cF+D:!yOE!tT$!&Xl$D!02^FDJO2SD!-M_1!#[g7!#[m3!s%:!%t}1!%tr+!+_e&?IO!%ti4HQ;x!%t\T8P!%t5-;!%sH/;!sP1N!s7+?L!sP;!#e&%;Q:6!$h4$!$;o?!sv+N!sv5!$;~'!%uI0:8!s\+!%tk$;O2SDL!sf=!$iaF!#eea!0ZI$!/$c+DM!suD!$:$9`!%oVC78!$g^,!%rm`!%pL$!%oU+!$?Te0!%sa&DN!%teu?!#40%O!t&$!%tRy!-;Ur!#iqD!-;:<!%jzY=sQ5TQDO!v?+!sjV!x/&!#my&Q:BO!%pcK!t>W!+fH$!#p0'!#ofG!+j^L!$Gra?X!%y^1!t<B!-?Kp?\O8!s$;!%mijpB013!%lA$5i3D5__x!/+~$3D!sG$!,{-y!s%;Xf0!/'H%Q1Uf5O2SDPQ!,z@$Xf<f!3s,$?h!#hV%=f:O3SDQQDQ!#p}%!-=s6=f!+7e,Q!-=p%f!,6h$If7f>O!#oD+f?f@!5@0$!sW-!t\$!#Ng$f>O2SDRQ1If!49[&SDS!%j@$8O!#ns%f>!$59+!s`,=O2SDT!t_$!s`+U!s`%=O2Q?jfP!#@0-!s+h!%k0_3D!s>$!,}aY!#rg9!+a?%!#rH%1SDV!x\%DV!#B_-!#C>%!s7'!#DZ%!+6L%!#qf,!&uK'3U!#rv3!,0y+!#rs,!,1N+!#rp,!sl:F!sW1IQ1U!#n0+R!#nm1!#Df%WO2SDXO2QDX!tU-!tJ-!u?'!sD&S!sD+!s0$E!s0+:!s0+l!t,&QDW!t:,fap+01@p+01AfHfifup+01Hp+01afLfQp+02=p+02@!$>o$Q!~|$!'S&~!'S&M212RpB213C!s+'!#t[&!-#6/1!'A}/!'S\$3!'S\Bi3E3Hnx!sS$E!'CfG!+swD3F3Hd!s3$3F!'SjV!$HH6!%YT4!%X?-=8!$Hd+O!$Jc3f!$Jc-!%ZT%!'N9=!%Z8-!}%$Y!}%&Y!td-2!#5H1!u5-!$I#5!$u<%!'Sj0!$p7$DZ!$I?+!u15!2=t-!s3$D!1ti>2g!s],!u1%!1ti%D[!tB/!u/+!$J0$Q!w#0l!w#+!271-=d!$J,+!tt5!26w-!s3$=!1^N?j!s],!tt%\!tt&\!tR,!v}2!tl'!28w'!$qr%D]!vw6!28z$D^!$Jo+!u%5!20T-!s3$D!3rO>2k!s],O2SD_O1SD`!u+&`!tE/!s$%SDa!$Gs%!u/'o!u/+!tl&b!vx'y!$KJ+!tu5!2&>-!s3$=y!tu?n!s],!vx%!1g'%D!1g'%!$K{+!#bn0!&U/$!#]b2!%O}%!#wS3!$Ks%!#Uv<!sL$2!#Y$A@!,n#8!#7z$1O!#bk52!t^5!s>$3!t^C!sL$4!t^C!-&V9!#^d,!1zX%!tf,@|!t_2@~!tX@A!0To@A!1$x3!#beE8!x%79!x%::!x%H;!vIBA8!vID!$+[$Dd!ti/A=!tb2A?O2SDe!vO?!&Y0@A!#iG9!#b/&!#mA+!#iw%fO!$E41!sM$!%I/+!$&8$Dg!v[3!sP'!%I5+!$&'$DhO!#`EB!s^$!%IC+!#hi%!1@XFDiO2SD!,ys=3!-<>2!t0,!u5&!%Ky/!#c`8D!#c`M!$']$D!1@@8A!,}~/A!-5:+AL!vAB:!t&&!t4&!$+;$D!1@GFDlO2SD!,{e8A!,zQ/A!,L@+AR!t^A!#cc'!$Q-$D!1@@FDnO2SD!1@@1!#O<A!$Gf8!$v2,C:!$uc0!$u`~!$Gs24Q2vO1SDpO2SDq!#`@'r!#\4p!$G#s!#ZJ@q!$IE/!$GQ\Dr!$GQL!$x`+!$v&~!$v&GXf1f3O2SDsQC@Q7H!$Fe~!$Fe4!|\&t!#O#%!'^v+!#Q;,E!$Fe-EO1QDt!$Fe>E!s],!#@~$u!#@~%u!tB/!#Dv&!#Q],!%M++H!#Rg3E!#Rg6!sW$!#Rg2!sl:F!sW1:!s5+!s0$F!s[/fQfTfzfH!$FS~!$FSR!ye$!$uE8!'mT8F!'l`\O!&Lj$Af0O!$tg$i3G3Hg!#_M$G!#RA8!s~%212zQBhQ1@Q@0Q@2Q!&,m&!&,I$@CQ@D!%Dj$@MQ@OQ6RQAyQAzQA{QA|QA}QA~QB0QB1QB3QB4QB5QB6Q!%:;=B8QB:QB;QB<QB=QB@QBBQBCQBDQBEQBFQBHQBIQBJQBLQBMQBOQBRQBTQ!%059!}d?!#8i2!%/+E\!#8JeB]!#87'v!#87~!#87eB^!#7e]v!$X8V!sH;!/rV+!/o/+!-cf~!-cf%B!/#q,B013!&U`$7!z%T=vQ!#8^%G!#g;%!/m83!-cD0AQ16Q:h!/l~&fD!#9;=!#9Aa!s+$!&PeA!#9e$BbQBcQBdQBeQBfQBg!#9%%!%07'=!#9e6=!#9e-=!%07C=!s],!#9e$!/l9%Dw!#J]-!#9e5=!#K#/3!tR5!#9e2=!#9e6!sl:F!sW1:!s5+!s0$!%/}4r!%0#&!10,$!%0#~!%0#L~!%^HG!%[6$AiQ!%Un&AqQAx!zN$aQ:k!w~$!&64&lO1!#]J+!&42%!%TN%2SDx!%Su7k!%Su$iO2SDy!&>37!sr$!#Vz+!#]Z%!&6C&j!w^%!&6@0!+Ej+!%O~%!sx%!sW'Q=d!&>B3!#_k+i!zu1!&6L'!u@%!#_/,3SDzO!td/!$~q,2PQ!sC%D!sC1!%X62!#a$-!%X6'!%']1SD!+y>&!uD&!%X6,j!%X6$Dx!#ac-SD!+y7&Dy!%Wh+!uX$!#a<+SD}O2Q=dO2SD~!tl%!%Wh'jO1QD|Q!s>'1!%Wh&D}Q=;O2QDy!%Wh$D!+xh&!&:w'I!w+-1PQ=d!%Wh5l!%Wh,!uv&!v2%O!&Fh3l!v$1!s$A!%&$'2NQD!,>`+k!w`4!#`H$l!tQ&!w&%E0!wt+l!wt<l!wt7!+KA2E!+#?&n!wt4l!%]+-l!t?02SE!+yx&@^!w{,n!vH+!sK&3O!,-n0!tB&4O2SE!+yk2lO1QE2QE!+yk2E3!si&=!&3Y$@^!x=%E!+ys&l!x=3!tz$PQE4!x=6n!x=-l!x=An!vI1!s$7!wo6m!t'&!#fE$E6!vV+m!wo<m!wo7!%3[02SE!4qk%2o!wo4m!wo/m!t?02SE8!wo'c!wo,o!uz+!sK&9!wo2!tB&:O2SE;!wo2mO1QE8Q!s>'!wo,9Q=mO2!&=?$2UQE!/v_&m!wg3m!wg&!,&h,@a!t_/!w[=o!v51!wY:!#82%3!|5,!x;$C!s:$!s5%2SE<Q1{Q!&>4$mO2SE=!#7x7nO1QB!#7i+n!#7i6!ws+!#j2&!#7i,!#k\%!#7i1!ti%:p!xm0!#7i/!tw&!#kx,3SE>!yK+n!#3/3!sC%D!sC1!z&3n!z&7!%9k1SE?!#bu%0!z&4n!z&%E<!#nT-SE@!y{&E=!&g[+0!y{+!sK&AO2Q=yO2SEB!yi2nO1QE@Q!s>'!yi,AQ=qO2QE=!yi&?!yi;!u9$PQ=!,,G,@d!tM/!yi<!tv%!ut,!s$A!#7]+!~O'!2l=%!zN&!wH'o!wH;!vr,!wH-!tR-!%c]$EC!tk&2!wH3!sQ$!&lK'!{G+!x$'!,Rq$=QA!,Nl+!%=P$G!sK-EO2Q@!{Y$F!wO1!sv$EDQ!s>'!wO,!6B12!tj+O2O2QA!,Nl%EC!&l@%0!wf2!tw%PQ@m!#7:432!&l@,0!wr8?=!wP5!v{81!v{71!v{+!&??$EG!v{&3!v{41!v{/!&Id'!'Je%EH!%q@<32!&#<$!sN$I!wB,3!uP+!sj&!6G+,!ta/KO2SEL!wT21O1QEHQ!s>'!wT,J!wT6!&G8+EI!wT&G!wT&1!wT3!uP$PQEK!wT63!wT-1!wT9>!wR8!#6s&!-X0'!z7%!&HL,O2SEM!v\83!v\-N!#7,6!sr%!#H#+!#vj'!uG%2!#7<5!xf-!'LK$!#7<,!su/!sH,SEO!#7N3!uD$:p!yr0!#7N0!&K3&G!tW+SE!+/O'!th'!#7N-P!v?/!#3+92!{/7!%HQ1SEQ!{/&4!{/42!#7N%M!t8-2SE!6H9&EN!za,4!x]+!sK&SO2QEOO2SE!1+$1!s|$ERQE!1+$2ES!zO6!tr&UO2SEVO2QEN!zU&Q!zU;2!zU&!&VI5!st$!tv0!zU-?!&gq9!s$%f!,B<433!v}7!'Pi1SEW!v}&6!v}44!#3--!{W,!ui&!/P?=3!2uJ$34O2SEY!wK,6!uS+!sj&ZO2Q?AO2SE[!wK24O1QEXQ!s>'!wK,Z!wK6!2qa'QEY!wE&W!wE&4!wE3!u>$PQ?A!wE66!wE-4O!~t7!#<>'6!ve1!s$3!w<3!'T[1SE\!sn&7!w<45!w</5!w<+!&OO$E]!w<>6!w<%5O2SE!#Kw+!%0K$G!sj-_O2Q?BO2SE`!w<25O1QE]Q!s>'!w<,_!w<6!u@&aO2SEbO2QE!#Kz&\!wB&5!wB35!wB&!,o>5!st$!tv0!wB=7!vk1!w@6!#7L&!&}%+!wv$C!s:$!s5%2SEc!vd87!vd-d!#7L7!sr$!#7L,!|W&eO!#7O&6!#7O6!xq,!%UK%!#7O,!sx-!sH,SEf!#7O3!'#@+!vB&!#7O3!uU%!vg&!tW$SEgO!ty/!#7O1g!vB/!#7O9!2vZ+!{:-!%Wl1SEh!wf&8!{:46!#7O%c!t8-2SEi!#7O&d!zl,!'%h+!sK&jO2QEfO2SEk!zl26O1QEiQ!s>'!zl,j!#=Z&DO2SElO2QEd!zZ&h!zZ;!uD$PQEf!zZ68!zZ-6!zZA8!v31!s$A!#7[%!vo'!{>,!$4$%l!s2-!vl-8!#3$-!',L/O2SEm!#3$=!2ys$38O2SEn!w:,:!uT+!sj&oO!#CF0!2wv$EpO2SEq!wL28O1QEmQ!s>'!wL,oQ?EO2QEn!wA%!u]+!vA,!%=c%;!vM-!wW,8!wW&!'556:!wW-8!wWA:!t<1!s$1Q16Q?xQ?y!#3</!-ku'!sc%!|e$<!s5%2SEr!vx8;!'8b+Es!#3<7!%>j,E!t]+SEtO!#3<&:!#3<6!&+0+!%=x%!#3<,:!%?#$!#3&2!u5$!sc'O!#3&6!uC%!v^&!tE$SEuO!tg/!#3&1u!v0/!#3&9:O!#3&5!&,p1SE!,c'%!uD'!{<-:!#3&%r!t8-2SE!,b|&Es!zn,<!xk+!sK&xO2!%B%$Ey!z\2:O1QEwQ!s>'!z\,x!#:p5!2WS'QEs!#36%!,bl%3!'<l3!uP$PQBG!z]6<!z]-:!z]A<!v?1!s$Af0!vM,;!~c/;!wf+!%Fs$!~`=<O3SEz!sP%2!vp,=!t~+!&3/%QC!3lp'!vj+<!tA/!|3,<!tAB=O3SE{!sP%2SE|!tD,>!tD+!y4&}!#3~1!%E9$E!4L+/!x,%}!sN&BPO2SF0O2QE|!#3n1!&3}1!x7&<!x73!74x%E~!x76>!x7-<!x7A>!t<1!s$/!vc0=!vc/=!vc+=!vcB>!#3f$=O2SF!0`e+!$Bz$G!sg+SF2!v`2!$C9$F3!v`4F2QBQO2QF1!vU2!#v_+?!vU-=!vU3!sM$PQF!/$O5!s_$!tf0!vU4Df!v=1!#6z'@!v0+!vo$C!s:$!s5%2SF4!v:8?!v:-!'<l7!sr$BmO!#6h&>!#6h6!#yO0!#6h0!&+m%!#6h2!2#k'3!#|G1!#6h'!u1%!v%&!tE$SF6O!#61&>!#6h3F6!uv/!#6h9!&-m+!#6h,!&+c02SF!#ji%!uD'!#6h,>!zA%F4!t8-2SF!#jb&F!'<T+!uX%G!sK-9O2QB`O2SF!//:1!s|$F8QF!//:2F9QBUO2QF!'<:%F7!yi;!u9$PQB`!yi6@!yi->!yi9!+H67!s$,!37a%!tz$?!};/?!w9+!su%!};=@O3SF!u2$?!#6;-A!th+?!uI'!}8-!$LR$F<!}84!sf+B!sf+@O!#3`/!#:7'!&oq%SF=O2!th8AO3SF>!si%2!~/2!&p`1!wD&@!wD3!sM$PQA!#:o6B!wD-@!wD2DjO!~#/!uT4C!s`+A!uT:!/'}%!uQ:B!~<%A!uN4!&rd1!uN&A!uN3A!uN&H!uN6C!uN-A!yl8!#8-'C!t<1SF?O2SF@!up-!#4q&!,%H'!xG%!~f$!s5&2SFA!u[8C!u[+SFB!#4q7!sr$!#Dm,!&ut&!u[%B!#5$6!v?,!-Co%!#5$,BO1QDk!#5$3!&ii+!v,&!#5$3!t[%!vR&!tE$SF!v:$E!tV-!#5$-C!v,/!#5$9BO!#5$5!&wb2FD!wQ&!-Ij'!#5$'B!#5$%A!t8-2SFE!#5$&B!zM,!,,%'!sK'FO2QDkO2SFG!#5$1BO1QFEQ!s>'!#5$+F!wP&A!+dX$FB!#50%D!zB;!uA$PQD!&`g5!uD$!ta0!zB=D!v03HO2SFIO!#5L@!}I5E!t?+C!t5-ANO2SFJ!}=:DO3SFK!sZ%!}@3!&{t1!u|&!/742!u5%P!#5s/!$WL$FL!v66F!v6-!-Ko@!$J+,!sv&MO2SFN!ux%!&0+/!v`,!,2463!,24'3!,24,3!,3B+!~A'!-DM'3!,%M'3!uY$FO2SFO!v_8G!&s$'SFP!~A8!sr$!~A-!,20%!v\&F!~A7!$MS02SFQ!~D0F!$Oc$!~D3!,0F'!$PN2!~D+!sd%!uv&!,0P$FRO!tg/!~D2R!v0/!~D:FO!~D6F!u83S!xC&!,i[%!~D-F!~D&O!t8-2SFT!~D'!{H-H!yQ+!sK&UO2QDtO2SF!-T41!s|$FTQF!-T42FUQDoO2QFP!~<&S!{>&E!{>3!u9$PQD!-8:5!u<$!tY0!{+=H!v$1O2SFWO!~9?VQFQ!&g,%!zX+!,,$'!&zH$!x;$I!s5%2SFX!zX8HO3SFY!tp%2SFZ!z[8G!z[2G!z[0G!z[7!xI,!,0B/H!su2!sH,SF[O3SF\!zm2!-P]'!yX-!zm1!uX%!w,&!,1%$F]O!ty/!zm2]!vE/!zm:!%i&$F^!zp3G!uM1SF_!x/&!s5&`!zs0G!zs&X!t>-2SF!-P^&F!0AC+3!,1#'!sK'bO2QF[O2SFc!zs2GO1QFaQF!70Y2Fb!#B>5!tf&dO2SFeO2SFfQF!0A`%F_!{;&F!{;3!u\$PQF[!{;6I!{;-G!{;8BvO2SF!#H`%SFh!{$9!$q9/!so%!$q91!~c&!$q93!,Q]%!$hO<!sL$!2p-M!%m3%Fi!$m?8E!tC+!$vN2J!tp5!s>$K!tpC!sL$L!%ZJM!&:9$F!$o18CiO2SF!,cQ,DD!te3!$s_,!sq&lO2SF!,cB2F!,cB7!s]$!%mD$F!,cB4F!,cB6FoO2SF!,cB2Fr!$w7G!%l|$Fs!y#3Q!y#:!%kq$F!/pN1SFu!y,6!2qA5SFv!y0<!%U:$F!$zx1SFx!$wX5!sR&yO2SF!1dy0!sI+!%ki$F{!we>!%7>$F|O2SF!%nt2F~!we<!-@}$G!%nm4G!%nm6G0O2SG!%nm2G3!$xM2!2G]'3!,{Z$G4!$xM7!2GI'3!,-d$G!&<65!sP%!,+#'3!,{{%!$u/A!s[$!,'D'3!1jD$G!2y`FG!1br3!$xG/!,/C$!$xG1!,{|5!s>$!/b-$G!&>4?!sO$\!$xYM!,-Y$G!$~H;!xF%!vO,!,}Q%!wE1:!v>1!,|&%!wB4:!sg&!sM&]!wBH:!sx&!s[&!+l_$G!+`0FG!-<#:!#:8-!,09$G!+^%6!t>/!1g0=3!+y$%SG!2g7A!sW+!+l$$G!2ydFG=O2SG!2yd4!$a@;!&qaD<L!1d>/!s2/!&Bmp!+H>+G?!$iK_!1aT%!&B]'G@!$iKp<!$ierG@!$iKC!/ul;G?Q7>!$iK17?!$h[Q!$y`c=vQ=w!$gn%4Q!&B/17D!#Au'!&pj%Q7Ef!,Po%f;!{j/!zu-!,u+/!s+$!$ywY!|M&!#Y`&!,;R%!#JM'G!s;&!$g8+]O1QG!&A^?]!s],O2SGBO1SG!/3y%GC!tE/!um'!t9%F!t+'!sH,3!tU5WO3SGD!s>'!u&'!$g>4!so:F!sW1:!sQ4fl!&AK$SO!1Fv$!%{:~!%{:L!$x`$!&AB7EO!#X2&!#H'%!#U:+p+033!7L[$!#L01!#Kv'1PQ1{Q!#P<$GO2SGEQBrO2Q!#Kr+GFO3!#Ko3GF!#W'&!s}+!-vn&Cp+03!vl$HO!'j&&!#Ua$GG!tC0!#Qn3IO3SGH!s`&SGIQBu!#k]-!,Tz'!su'!$Jt2!#Ii$GKO2SGL!u'/HO1QGGQGL!#[=1KO!#PD&IO!#Sc&K!s5%2SG!$I'8JO3SGN!ts+O!#Sc7!su$!th%!#K0+O!#Sc&I!#Sc6!#V++!-uQ%!#Sc,!su-!sH,SGPO3SG!/b{&X!uJ/!sx'O!#Sc6!uX%!vi&!tZ$SG!#[R+I!#Sc3GR!vE/!#Sc9!#QJ$G!-D6'P!s>,!u'1T!#D/%!s5&U!yZ0I!yZ%GM!t>-2SG!7ak$=QGO!x|,!-wd'!sK'WO2QGPO2SGX!#Sc1IO1QGVQ!s>'1!#Sc&GW!#?f5!tf&YO2SGZO2SG[QGO!#Sc$GT!#Sc%!#Zn%!sp$!wg,PQGP!#Sc5K!#Sc,!#Y-%!#Sc'By!#5Y$SG\O!#SV5!$+P0J!|o/!~O$J!|o+!#Ql$!|l@KO3SG]!s]'Ck!|i/L!tp+!|R&^!|i2!#Po$G_O2!|f/K!t`/M!s8%!t`'K!t`ELO3SG`!s]&SGaQDEO2SG!$Zc,M!tf+!w]&cO2QB|O!$Vv%5!7F~$IQC0!#SZ-fxfZO1!xY'!+B<&!,`T%X!s5,QCv!x5$!+#?;3OO3SGd!sU%2SGe!sN$Xf0Q!#kD-!,Z@'!&&?%GfQC7O2SGg!#7]$2iSGh!,:t%!4=L0!tb$!4=L%!#T;%GiQFqO2SGjQGh!&R&2!v,$!xh$!#SU$Gk!t_%!s}3N!s}-!&DS$Gl!#QM5!sA&mO2SGnO2SGo!uN$=!z}0QO1O1SGpf0O2!uN$!s'$!uP,q!-%c1!vw%yO2SGrQGqg02P]!sq&!/LY'!u?%!sT+!#U~-!tb&!#U~3!&,0-!u@&:!v#-!#U~2G!#U~6!2@K6G!#U~<!%x>$G!#U~2Gx!#\3/!tO&y!#\62!#X#5!s>$!#X#$G!0D;1SG!'Ms1!sR$!#X#6G!'Ms7!sU'O2SG!&m31SG~!#X#5!uS%H0O2SH1!#X#8!tx%H!#Q22FyO2SH!3d^1SH4!u60F{!u/4H!#NP6F{O2SH6!u$2H!'L;H!#Wf$H!'L;3!-TB9!#Uv$SH!'L;2H!'L;6!-TE6H!'L;<!#Wk$H!3M$1SH=!wA6!sR&>O2SH?!wA9!#WC$H!3}?9!sI$!#Vi$HAO2SHB!uH3C!#S46!s]$!#Hb$H!&9J3SH!1[b6HDO2SH!1[[2HG!#\B2!,DJ'!#U8%HHO2SHI!#\E5!,Y6'!#U?$SHJO!#\E9!,C&'!#Ki%HKO2SH!&]O2HM!#X23!sd$!,AA'3!,@C$H!3<R3SHO!uh7NO2SHP!uh3Q!#\W/!t_&R!#\Z2!-UL5!s>$!'8_$H!37B1SHT!u21!sR$!-UO6HU!z77!sU'O2SHV!u#3W!#\c2!vm,!t\&XO2SHY!#\i5!vY,!t'&!1Z55!sP%!';X'3!'i$$H!1Z<4H!-SY4:!t%&!sa&!'d~$H!-SY4H!-SY6H]O2SH!-SY2H`!#\{5!tb&aO2SHb!#\~8!tJ&cO!#\~<!+Gt$HdO2SH!%_;1SHf!|v7!s]$!'dw$Hg!uL5h!uL7gO2SH!#nj1SHj!#\xCz!#\T-SHk!#\We!+{w+Hl!#\WC!#Yl85XQ<N!%D5-!sM:y!+w}$!-O%Y=vQ16Q5d!21e-U!1#_$I!2yT%H!#os1!vw$!/[G6!wz'!0gF%:!yV&!s?,fsp+03?!-Nf~!-NfRQGsQGuQGvQGxQGyQG{QG|QG~QH1QH4QH5Q!#<6=H8QH:QH;QH=QH?QHCQHEQHGQHIQHMQHOQHQQHRQHTQHUQHWQHYQH\QH^QH`QHbQHfQHhQHjQD?Q!&U]3!v\'!vh/p+023O!&U]~!&U]Qp+01X!8Dt$Gj!#Nu5PO1O1SHnQGrO!#{V4C5O2SHoO!#{;2!#Ix$H!+@{3!-ou+UQG!+>h2Hq!#?g5!3|65SH!&fV0F!+@W2Hs!#?U5!#Ew$HtO2SH!&fV,H!'1c2H2O2SH!&fH2H!&fH0Fy!tc5!&fA0H!'1/1SHy!#GV/!#E{$Hz!#GV2!0v-5!s>$!#v:$H!1c;2H!1c;1!sR$!08h6H!2[q6!sU+O2SH~!u#2I0!#ETG!#um$I1!xY3Y!u?-H!#o'1SI2!xY6[!u,6I3!u,7!sU'O2SI!3sk1SI!#qG&H@O2SI6!xY-!4$:+H!0<P2I!&gb7!t6$!#CQ$I!&gb4I!&gb6I8O2SI!&gb2I;!tc'JO2SI<!tc-K!tc,!+9h1SI=!#>s3lp!#?V/!#@R$I>!tj5?!tj7>O2SI@!tj3A!#C[/!#DV$IB!#C[2b!x>/V!tx3!#H81!#?_&!tf5!-wy7!#@6,I!+BN2I!+BN&HZO2SIG!vY-!-oG+H!0:r2IH!vY4!#:k1!#@_$I!&WI3SI!1|^6IIO2SI!1|W2I!1|W&HcO2SI!1|H,Hd!tj,i!tj3N!z&7!tc$!'|`$IO!tc5P!tc7OO2SIQ!tc3R!#q7;!s%2!'j`E!&U:%4!+>{$!#w}1!sI$8N!+?W2!&U9$4f7!sT-!s2:!+?ic!+?^$5V!+?P$ISQ78Q!+?r-=sQ5SO3Q8g!1iJK!&Jc@d!%tu+B[O2SIT!#DU&IU!t$f:=O!&Rov!0o<?!s@;!1i[?!uA?ITQ5TQ!,;~+IV!#zXB!,J3<IUQ8a!%d}2!tK@!xr$!xl%!xx%=s!xm$SIW!s-&!&Vs&!&N>q!#{fB!}LJ1XQ2=!-qL%I!8QE$Pf!#BY,!&MO%1Xf5f6O2SIZQ:I!#|D%!1IV/6f=Q1If8f7O2SI!+m{'!%eW&Q1X!,8}$f!%5X%!tH&!1Io$I\!#d3$!2S4$!si%!&oH1!s+2!&KfN!#}AAf!0s#5!#5r&!&<$%3!&B+63!&B+-!s3$I!&<$>3f!s],O2SI_O1SI!&<$%I`!tE/O!#}84!&D7'3h!#}83f!%eM6!'ek+!#}5,!sl:F!sW1:p!#TS$!s0&!s[0QIQ!#I#/hO1O1SIa!u~,e!u~'!$bC1!s|'O2SIbO2SIc!#j\/e!#j\,!sL$fGfsftp+027!1M>~!1M>Ri3H3Hp!+G6$HQGkf|O!%1^&NO1f7!#LK'!#nk-PO1!sJ,O2SIdQHoO2SIeO2eQGep+01HO6!#qi%!#ob$NO2SIfQGnO2SIgp+01B!t&%IgQIeO2Q!+vV,3!/]@'!&s?$C!s:$!s5%2SI!+ki8PO3SIi!t9+jO4SIkQ!#|E4!sx$!#I7,!#N+$IlO!#|H&!-Mw$Im!#|K2!'5J+!-No/!sZ'QDHO3O2SInQ!#|9-QO!#nT/Q!#|94!uO%!#r\,3SIoO!tm/!#|90!sC%D!sC1!#|92!'K1+!#|6,!'412I!/jp%!uG'!#|3,O!#w<$Ih!t8-2SI!/ji&IjQGfO2QDHO2SIr!#{r1OO1QIqQ!s>'1IQ1=QGgQIj!#{J$I!/iX%!v1%O!#{J,!tp$PQD!$jv,Gp!#uo/Is!#7s+SI!8LH'=!u@,!uY/!s$;SIuO2SIvO!+o\2C!$m%%!+QC&SO!+xe93RO3SIwp!z8$2SIx!+xk>3SO3SIy!te%!+xk/3U!+xk9!sT%RO2QHvO2SIzp+01F!+xQ,3TO1f2QIz!+xQ93U!#4z${!+xQ1DKO2SI|!tu8!6gx$3SO2SI}O!$cl&I|Q!s4%XQI}QI|!wy%!+xQ9V!tD%~!+xQ1!#dB4!0e%%SJ0O2SJ!w&9!/d?$3TO2SJ!#<R%J2QJ1O!+xh,!,#s'!&^^$!|a$W!s5%!+xh?W!tw$J3!+xkC!37o%SJ4O2SJ5!tw8VO3SJ6!tD&SJ7O2p+03D!+xq&pB!+xi-J7QJ5O2Q6R!u<,!03X'3V!u<+X!s5%2f6O4p+03Afc!+uq5!#W#$J!#to3!4<M%!#to3!#Vq$J!#to2J!#to6Y!#Q;5J!#to0H!'b81SJ!'r$0!t=&=!#ZI2YO!#ZI8!#u/$J!4-{1SJ?!#ZI5!#XB6J@!#ZI;!#XB$J!&Jx1SJB!#^/5!#x5$JCO2SJ!+B&,H!-#82H@O2SJ!,xF1SJF!t|0H!+Cd4JG!vd1!,|j1SJH!#\-G!#uV$JI!xk3`!xk:!#WF$JJ!t~3K!xk6b!v|7!+AI6!sU+O2SJM!u?3N!v|6!sR&OO2SJP!#pd3!sI$!#s=$JQ!u=3!sI-!#XB$JRO2SJ!#um2J!#um0Ib!uA5!#uf0I!'Om2JV!#uT,lp!#Dh/!#Fq$JW!$W[7!&a\'!#qv%JX!u:5!sP%!+Vg'!#Hm%JYO2SJ!4&W1!#Z%3!sa$!&$I'3!&bK$J!'Tj3!wo6J[O2SJ\!u_1!#]V/!+U@$!#]S1i!yc5!s>$!%~^$J!'<i?!sO$k!$WdM!&_n$J^!ts9!#\x&!vX,!tS&_!$Wg7!vD,!s}&!4+\5!sP%!&&&'3!%|/$JaO!$WmG!+-$'3!%wv$Jb!wNGbO2SJc!uY;!#9p'!tY&d!$Wp:!tA&e!|29!sI$!%r_$JfO2SJ!4_i?!sZ-!%yy$J!1bvFJhO2SJ!#yj1!#TZG!#^}8!+w7-!#^T48!+w#-SJj!s5/!s203!#_E+!sX0kO4O4SJl!#^tB!+via8gQ78QA!#Xx&SJm!suf!&Tl'8SO1SJnO2SJo!t0+p!#^1q=!#^KqAY!$Y6C!'1`;Jm!2I3'!u\+!+x<&!#\ne!#\hfA`Q:hQ:!&BF&!1~m6!2R>$J!30X/!1~m&!3/{$Jr!1~m&Q!+yC'4!#L\,Jsf5O2SJtf6!+yF,SJu!~4/!s+2!#\FH!#\@V!#3+%v!#F5%!&&&1!#Nq$m!#\@-mO1QJv!#\@>m!s],O2O1SJ!&Bd%Jw!tB/O!#\=4!&+4+o!#\=3m!#\=6!sW$!#\=2!sl:F!sW1:p!#7@$!s0&!s[0!#J:7!,G>$3mO2SJxQJi!#KL/!,H6$JyfMO2fGfzf{p+02>O!4Lm$!,d#~!,d#M!+}3,X!+}3;W!u]%VO2SJz!+}3%!x~+f!#\C&V!vx/PQJzQG!x;$!#\L,!-we'!#LI&{!#:v5!/LS%O2SJ|!%3Q'!t8$!xf'W!t81!u%7!7'l$3WO!#`j6!$C_$J}O2SJ~O2SK!$N/0Y!tt+!#N#%!tq4!$t7'SK1!+@W$!,|0&!,ts&Y!tqE[O3SK2p+03ZO2SK!&<@&H>O2SK4!vX2!3~H'!#M\%K5!te6!$r%%SK6O2SK7O3SK8!#Jr/!#M=$K9!#Jr2!2r:9!$CT%K!'O~1SK;!#Jr5!2r=6K<!#Jr;!#~|$K=!#Hi1K>!#Pq/!$gU$!#Pn1^O!#Pn8!#MH$K!-Nl?!sO$`O!%%|L!$Bj$K@!#CX7I8O2SKA!#LU8!t]&BO!#LU<!t'&CO2SKD!w'3E!#CL6!s]$!#OQ$K!'Xw3SKG!u>6KFO2SK!'W?1SKI!#Q<G!#NG$KJ!yH3e!yH:!#MU$K!1@[2KL!yH6!2q~6KM!yH<!#N1$KN!u?3O!#Q<5!sR&PO2SKQ!we9!#NV$KR!we>!#N>$KSO2SKT!uH3!/t\;!#K~%K!/t\4K!/t\6KVO2SK!1x,1SKY!#QY2k!#L_1KZO2SK[!#Q\5l!#L_1K\O!#Q\9m!#LQ1K]O2SK^!ua3_!#M73!sd$!&@0+!#KQ$K!20?3SKa!uh7`O2SK!1wr1SKc!#Qe/!t_&d!#Qh2n!z7-J!$9D2Ke!tx1Jp+040!y}7f!y}7!sU'O2SK!5BF1SKh!#Q_2!#?:02SKiO2SKj!#Qb5!vG+!t''kO!#Qb9!&Gp'4!&:8$KlO2SK!%612K!%613!sd$4!&@?'4!&3;$K!%684K!%686KoO2SK!%682K!1Av5!te'sO2SKt!#Qq7!tJ'uO!#Qq;4!&<N$KvO2SK!$@<2Kx!|g7!s]$!&1<$K!$>b4Kz!uL7yO2SK!1Bb2K|!#Il4!'N5A!'bP1:3Q8L!-WZZ?!3i1/!2x=8!$2z%9Q:6O4SK}O4f9!#S429!s_-9Q8P!'b+0!sh+!tO0!s~,4!sy%!$34k!2uv/vO2!s1&8SO2O3SK~Q8V!$,P&]!+I/,vO1SL0O2SL1O3SL2!$3OfK~Q78Q!srL!&q8D!%/5D!-PDD8_!sH+!3^'+O!'WHw!+H1h!s%5!#FH%!4L=%L3!2nw$7O2SL4O!-6=$P!$/I%L5Q1P!$/i$SL6O2QC?Q1Xf3f;O2Q?jQ?k!#SR%!-DK'fAQ16fBQ!2ms0CQ16Q:If!%-?%SL7Q:KQ!2mC$I!#3:-!s+V!'UKY!%/2_!#4n%L!'K~%4!&D}+!#R2+4!67h-!s3$L!'K~>42!s],O2SL9O1SL!8s~%L:!tE/!vb';!#RZ-4!&F;'!sK$3SL<!t[5WO3SL=!#Sj-!s]%UO3SL>!#Sm-!su5?!t<5!s]$!4tA%41O1QK{!#LU'4!&Fu'!uG'A!t$/!#C#2!sK'BO2SLC!#M{64!&L2$4!uq$D!s\,!#@P$44!t~/fGfS!'V/+p+02@fnp+02Cp+02\p+02_p+03LO!#TX$!$1[~!$1[MI5Hful!~x$3I!~<$!/qC=i3J1!t+$3JO!%1j$!,RtCp!,Rn,!s+$!,Rh&IkeQ@PQImQIvp+02mg02R@SLEQInQIup!%z$,OO1!$0A%C!1qs2!$-81!{O$CF!s+$E!{X$:!sK52!#3+,!#Zi/!sr61!$0|4!$/g-DH!$/+-!#]{2OO!+T/1D!&,|'!+S[1!$,i1!tE$!si$!&Pf+PO!3OX$!1wW%!u,-P!{~&!v93!+=p0!sE/D!s]:!tA+!+qw0!+>a1!v];!0LX&SLF!tY3!+#i03SLG!t\3!sc,H!t_3Q!#3M'I!tb,!+$c1!vV3!'aI/O2SLJf!/Xn/!'a-$!vS6!0kU'3V!vS7T!vS:T!vS4!so12SL!/XG4!t?$!/YE'3W!t?7U!t?:!0OF3!so22SLL!v11VO!$+w,O2SLMf!+{:/!%SA,Y!tX7!7[`93!7[`3!%Sc,!#\\$LN!uo2D!t3&!sv8Y!sv4!%P`4!uK+!4]}'!t9'Of!+{S0!7Wa93!7R~3!%PF3LP!u&%GD!sJ,!%B&+!/P:%!tV'^!tV+!sc$f!+{Z0_!t;4!$uF1!#Y'/!#Z>$LQ!#Y'2!$[1-!#X$-!$%G$L!+VB2LS!#Y'5!$[C6LT!#Y';!#Z^$L!+VB2LV!#_M/!-HI$!#_M1dO!#_M8!$FX$L!1q21!ty1!sO$f!#_MM!#[~$L!2Q\3!ts$JRO2SL!$yB,IbO!#ZT<!sq&ZO2SL[!vq3!$x}0KP!vj5]!#PY6PO2SL!$$G1SL_!#_%Gj!v{2!s;$k!xy:!#ZP$L`!v{?!sO$m!v{I!sR'O!%Xk?!sL,SLa!$#y5!sF$!#['$L!wA?!#XW$LcO2SLd!u9?!#CJ,!#Xa$Le!uDFLe!u==!#CW$1!}L'!#WO%L!'[B7!#E~,!#Dp%!'[B:4!,/T'!#WZ%LhO2SLi!uRA!#E35O2SLj!uYGjO2SL!'Yb8!tV-!#^T1!t0%!u81!s>$!&_$$Ll!t~?!sO$6!$1>L4!&X7$Lm!wQ<:!vX1!tS&!5/v7!vD-!s}&!3XY:4!&]#'47!sP%pO2SL!5/vF4!&[A'4!&V/$L!5/vFL!5/vE!tY'!5/v:!t>'!5/v=4!,Z5$LuO2SL!5/vI4!&PV$L!5/vFLwO2SL!5/v4Q1!#U2&!$h}?!#[{%3QBW!$0L,C:!0TNm!0T>$!-xh%~O2SLy!$-{&Lz!#[S_!t$%!']`+L{!su`Ly!-#@/SL|!su+77!'IxY!'Hd47Df6!xs/!w~-!'Gx5f0!#@R'4!&_B'!z5%!{c&7O!#8V%4!&]`'4:O1p!8r$&GfGO!tt%!0U5~!0U5~!0U5~!0U5D!#Ne7X!s8,!#;b%!%'%%6Q1IQ!+~5'!s;,!#EC,P!#Q+-P!+~5CP!s],O2SL}O1SL!0O_%L~!tg-2!#O_A!sO$!#OD$M!-h[/!+0;,Q!u;-!#8a,!%&T%M1!#Or+!uM5Q!uM/QO1QM1!uM?Q!s],O2SM2O1SM3!uM%M!$Yy,!uI'SM4O2Q!#P48!sR$U!wb4!85t'!%{j%M5!uP6!#N%$M6!#PM+!uP5!85w-!s3$M6!uP?T!s],O2SM7O1SM!9Yl%M8!tE/!wu0!u+'W!u++!%-9$M9!u+6!#PO$M:!#Q:+!u+5!0V[-!s3$M!1uX>3U!s],O2SM;O1SM!1%s%M<!tE/!u&&!#QT$!u+'Y!u++W!yY:!#Oe$M=!#Qc+!u%5!8+W-!s3$M!0^7>3X!s],O!yV$!9Qr%M>!tB/!w&-IQG!#R;,!tN5Y!tN/YO1QG7!tN?Y!s],O2SM?O1SM!9P'%M!6el%!#Ro&O2Q!#RX$!v31!$0O$MA!#Rj+!tc5!7||-!#Rb$!sg-!#Rh$MB!tu?\!so,O2SMCO1SM!9KR%MD!sn/!tu$!#LI-!$0m2:p!$0m8!s>$!$/6$ME!#LIC`!#LIM!$/h$MF!#C/8!$25+!#R;2!$XT5!s>$!#Ti$MGO2SMH!tv=!sR$b!#R>M!$W}$MI!tv8K!+i2/KF!th2JOO2SMJ!vV>J!-FcFJQO!#FN3!#QuE!#SU$M!,183g!xU:!$/~$M!%Rg2M!,186i!#Ws5M!,18<!$0^$M!,182M!,18&KSO2SM!#Ym,K!/fk=!$/m%MRO2SM!$[j2MT!#HI6!s]$!#TP$MU!u/5!4,b6MUO2SM!4,[2M!1#5&K]O2SM!#X$,K!$W,6lp!$+I-!#Sl%MZO2SM!#X/2M!0~a8!$+I,!#Sv$M!%R-4M!%R-6M!to$!%R-2M!0~a/!t_'!0~a24!+8Z5!s>$!#TJ$M!5^v2M!2N<1!sR$!+8`5SM!2N<7!sU'O2SMe!u#3!4,4&KlO2SM!4,,,K!#P~;!#VJ+!#UQ$MhO2SM!%9'2Mj!w74:p!#ua32SM!5^I3SM!5$#6MkO2SM!#Sb1SM!2M8&KvO2SM!2Lz,K!4&5=!#T$%MpO2SM!-c72Mr!{I7!s]$!#T8$M!4+[4M!4+[6MsO2SM!4+[2Mv!$#J7!$09P!/aC'!+kO/z!/a'Y!$/<1?N!$/&-SMwO4SMx!$0$/2!$0?+!4rh&:!$/`/SMyO!4%><4QK}!-$&2!#S0B!#RPD!#Q{E!%9/<!%YVD!%8m'!$0Wa!62y$LyQ=sO3SMz!/N|+?TO2SM{!$1df!$2j'!+i4%M|!2N+/!$^8qA!%;mT!+ih@!uQ?!+3~$!+nM,!%=@A!+jE>!s@:!%A-B5TQM|!vi':!&:E,!z=X!x7ASQ5T!#ZH+!v9G!2TPj!$9O$M{!zg$!zd,AZO2SM}!zdh!uS$!{X+SM~!va}!#^z'!#]aF!2UZ-N0!#_Qb5TQ!vN+SN1!uZ}!{{+!taG!uZ02!tc+Hl!$<6-!$<B~!$<BKB!38#I!s%5Xf2f5O2SN3!$;o$!4rB$f;QN!#Y$%1=f8f5O2!;V#$5Q17f<f5O3!$<7:1If<!3hw$!#R|'!+l`+!%F;$=O2fE!sF+DU!t5$Pf=f9O2f;O2QDRQ!+k|$<f>!sH&Xf<f=!#?n0!s+b!$<v~!3:t0!#Sx+4!7Ga-!s3$L!10e>43!s],O2SN4O1SN!wt$!sU$N5!#BT-O!$%S&!s9'!#D}%!'X&%!#]p+!#pn,6O!$iO14!,}L&SN!$BX'D!sZ+UO3SN!4ly'E!sr>F!sZ1!2^C%!t2&!#sy%!s~,!tv'!sz&!'_J'!s0%l!uF'Lm!uS/Dp!$=L/4!#hf$Bp+01CfVfWp+!8m&%ip+02Bfl!4cu$^p+!0[X$3N!3}z~!3}zV3!$;^$E!+-Z1!1/D~!1/D=!yK&yQIoQCBO3Q:lQ1yQL}Q1y!#b5/!#fb+!#gn$N:!{\,2N!#im$!$7p&!$0[-2Pf!'nn+!sB,!%Dc2!#B}$N;!sC'P!s>,!tO,O2SN<!#RM%!s5&=Q!%Di-Q!&=#-S!s8%2!#hB-SN!37`&I!2'E+3!2#@'!sK'?O2QM!s0$@!t~%!%E6'QO1QN>Q!s>'1!&B&&N?QD6O2SNAQI!2'@%N!5W{%!vO'!:-K%!%ED$!uN$PQM!0Cf5!uQ$1SNC!tb/!vM'O2SND!#UQ2S!vC3EO2SN!0n~%SN!-E>'!s$'i3K1c!zD$K!0P|&!$mY8QO3SN!t~$PO2SN!#bZ&HtO2SNJO2SNK!sd$6Q!x}1QM2!x~1SNL!y%/!sF&!y&,SNM!sl$!xn$!xC6!w}'f0Q!wc-N!wc:N!wc/NAf0O2Q!wE$!v%5!|-$iQ@P!#qI6!$C:12NQL}!uN+P!u-%O!uN0!sF%D!sF-P!{U8!y%&Q!{U3!,Yb2N!2TX%!s5'S!v80P!{U/R!wm&!#s@-SN!'#3&NK!{U,!+{@+!sK&UO2QCAO2SNVO3SNW!vs0PO1QNTQ!sA%X!{[1UQC9O2SNYQNK!{[&!2T3%!vZ%O2SNZ!{[,!uT$PQC!'h:6R!{[%[!th/!{[/\!{[3R!vI1!s$'SN]O2SN^O2SN_O2SN`O2SNaO2SNbO2SNcO2f^Q@PQNOQNcfT!s1$PQNbfP!s1$QQNafL!s1$SQN`fH!s1$WQN_f5!s1$XQN^f4!s1$ZQN]!|O$!5j]+3!&Ck+!s0$!3Bi%3P!#6;-!uN,O3SNd!sf$!zj&!}@&!%OD$QO2SNe!}''0O2SNf!uZ%g!#3g$f0!{&-!3}4'!wM/!t>%NJO!%P|$IQNgf0!sY+FsQFuQFvQF!&C[0!z+&h!#j42SO!#j48!#tX$N!#^:2Nj!#j45!4qO6Nk!#[~/H!$e'2NlQFzQF~QG1QG3!#heG!#pb$Nm!#he2!&ov-I!6[R1SNn!#hS5!1le6No!#hS;!#p4$N!3~N1SN!23Q&H!|w$r!tf,H!&zx+I!${P2Ns!t_0K!,V;3SN!#_Y6KBO2SN!#_Y2N!4e6&HKO2SNw!tQ-!/5r+!%y]/!tQ$x!#gX7!&:`,!$E5$N!$jU4N!$jU6NyO2SN!xP4|!#gX/!#ou$N}!#gX13!0W8-I!%Li2N~!#gF43!0W+5SO0!#gF:!$ES%O!+v21S!#u-'H[O2SO3!vY-]!t_,!$z42O4!#fz73!-Q1'!$y>%O5!tq5!-o^6O5O2SO!6s01SO!%&b&HdO2SO!%&[,H!$?]+I!-fD2O:!#f]:!#pU%O!-qC4O!%&M6O;O2SO!%&F2O>Q!#Q;1!%BTC!%z/$!#d8+SO?!$8E_!#b?$!/:9'75O3SO@!#bM$OA!%u@/!#W1+!swEO@!%zA+8gO3SOB!#[]$!sE%?d!%zR-!#V+Z!v[3!#8m$1P!%se%OC!2r;$!#E$%!s@$!4>r$L3O2Q1=!4=x$!wZ0!#Rf;f0!'F;/!%PR+!xv&!'I<&!zj&EQL^!#D[7!8V[$3gO2SOFQO!+=k,i!#?W'!sj&GfSO!v+%!%9]~!%9]L!#;x$NdO2g02RZ!#<,/!#=d,!#;u-NhQNjQNkQ!#::INmQNnQNoQNqQNrQNsQNtQNvQNwQNxQNzQN|QN}QN~QO0QO2QO3QO4QO6QO8QO9QO:QO<QO>!$B7Fzf1Q6{O4!|Lf5V!#c|'!0N|L!#`F9X!3s>%!sd'!sM<!#`p@VQ5T!}8&75!~+&H!#i{+!$AZb!|^$!-=W$!09Q$6Q5d!6BU'!#I>'f2O2SOIQ1If!}'%O!#]L2!$B+;!$[$&!&H=+!|3,!}8,!sI'fJp+02Q!|=~!|=U!{n~!{nN!#d2D!0[`2J!0[U0^O2SOJQ;zO3SOK!#y#T8O!5kk/OL!s51M!/Nn/ON!#xS1!,f:$!sF,!ss0!}sE!3+|-!sH9?!$~uDZ!#lA_O@!#<3/SOP!suD!5mBC!6O5-!sH9!3DzD!0H}D!#wM=!#uID!3Dr+OQ!#5dD!3E9-!vkE!#nK+!#n7p!%';lDsQN3Q8nQ1IQL!%tp$<7!&44:!%&N0>Q!%&N$!&3}&!%&K$!#mP$If!:t4$SO!8N}%?kQORO2SOSQ1IQ1Pf:f;O2SOT!sM$!#6j1!s+S!#m+B!%&dJ!#8^+!#M'%!+jx+!$BF0!#B%%U!#Z;%!,Mm63!,Mm-!s3$OU!$B4>g!#B1-O1SOVO2SOWQ1IQOV!tE/!wG'!#kz+!#Cj13!tU5WO3SOX!#m2-3!-r2&SOY!#m2-!sr;F!sZ1Z!#:p%f!#:z-!vS,!#;J6ftfup+025f_fcp+028p!1U~&Tp+039p+03AO!6|x$!-0%~!-0%MO6!#^=+!tm%6f;!%:_$!s$,Q1{Q!#e+$O!$}G$DO6!#`S/!#^B,3f0O6i3L5HkeeppB213L!/Th&M4Hin'!s:$Mi3N5Hlowr!s5$Ni3O3Hl!t}$3Oi3P4Hcb!-}n$Pi3Q4Hcd!s4%Q!$XP'!#m2$!+ux/213JpB!,Zu3!/##1R3Hub!sM$Ri3S3Hsz!s3$S!$YR1!+vz3i3T3Hc!s`%T!tU?!sS%U3Hc!-R0$U!sSEV3Hcm!sS$V!#p%11!$[%71!sLCi3W4Hva!%/+$W!sTEX3Ho!,%x$X!tOG!#qx3!/'IM!z9$3i3Y4Hgt!xD%Y!wv=!sT$z!#ef$!5Kx%!8<S&^O1f!{#$E!s4'=O!$W=%!s4$AO6!#4%$!s4$EO6!1Tn%ap+02`!s>%3e!tO$Ci3Z4Hus!t]%Z!#uABi3[4Hlo!sT%[!sTE\4Hd!<PP$3\!sTE]4Hcu!sT%]!sTE^4Hnx!sT%^!#vUBi3_4Htb!y+%_!#w'F!1{D;FO1Q1NQ>!#7+%!s6%!1{5+!'5w%!wS%GO!1{55!'hN%SO[!1{58FO1QO[!s>0E!s>&!1{56!tN$!1{50!tE$!1{5+!ta$!s?'!1{5BFO1Q>8!s>0H!t5+!1zt&!t/$!1zt4!'ie'2!'ie+YQ>9O!1z_8FO!1x1,!#9X$!si%=!sl,!sG,O2SO\!vl/O\!1z_B!x0:!u4$!,&$&!u/$HO!1\a&G!x<1J!x</H!x<7!'oX&O]!x<9GO1QO]!x<5G!x<9G!x<5H!x<1!1rf+H!x<E!su$!1_K&!s3$L!sj&O2SO^!xU5!'j[%!s3%!tH$!xU5!tP$:!sT&!xU+!sl%O^!tH&HO!<D@8!t3+!ue,l!s{+=!s~,!sG,O2SO_!xg0_!xg?Q!1z-$!xd4!yp$!xd'!u|&!xd'!sB$!xd,!34#%!x/%!tg$!xd3!3>K%SO`!xd9IO1QO`!xd5I!xd9!tN$!xd1!tE$!xd,LO!1{8,!xdCIO1Q>;!xK5I!xK/J!xK9!3e&+I!}z/<!x9:!#3b+I!x9+L!x9/!sG0O2SOa!x90a!x99!x'3J!x'/!1yP%!x''!sB$Of!#Ep%!34-&!wN%K!x'7!'oG%SOb!x'9JO1QOb!x'5!'qK%!x'3J!x'5K!x'1MO!1}Q,!x'CJO1Q>=!x'5J!x'/!uN1!/xt$!x72M!x7+J!x7/>!x7+1!x70!#3]+J!x7+M!x7/!sG0O2SOc!x70c!x77Q!1~:'!x7'L!x7/O!t3%!x7'!sB$Of!0Dl&O!x7/M!x77!39r%!x49!xv0N!se7!&P#%!xW5MO1f4!xW5!sx$!xW1!46-%!xW'P!vB+N!xWEMO1Q>@!xW5!u/'H!u/5!#mA$!xW2!#ip'!v-%!xW'AO!xW'4!xW0!zK,!s0$l!si+=!sl,!sG,O2SOd!xW0d!xW8!wC2N!wC/O!wC7O!wC;NO1f5!wC5N!wC5O!wC1Q!u-+O!wCENO1Q>B!wC5N!wC/!u/1!7'E$!wC2!%Or'2N!wC/C!wC+5!wC0!2'p+N!wC+Q!wC/!sG0O2SOe!wC0e!wC5Q!2&e-!w6$P!wC/Q!wC7Q!wC;QO1f8!wC5Q!wC5R!wC1!2#J+R!wCEQO1Q>E!wC5Q!wC/R!wC18!wC6T!wC+Q!wC/F!wC+8!wC0!y7,Q!wC+T!wC/!sG0O2SOf!wC0f!wC6!v^2RO1f9!v^5R!v^5S!v^1U!tI+S!v^ERO1Q>G!v^5R!v^/S!v^19!v^6!-7R'2R!v^/H!v^+9!v^0R!xR/!v^&U!v^/!sG0O2SOg!v^0g!v^3Q!2-%-!v^$TO1f;!v^5U!v^5V!v^1X!tI+V!v^EUO1Q>J!v^5U!v^/V!v^1<!v^6X!v^+U!v^/K!v^+<!v^0!xR,U!v^+X!v^/!sG0O2SOh!v^0h!v^4!vE2V!vE5W!vE1Y!t0+W!vEEVO1Q>L!vE5V!vE/W!vE1=!vE6!%'x'!2\=$!vE'M!vE+=!vE0V!x9/!vE&Y!vE/!sG0O2SOi!vE0i!vE1Q!211-!s\$X!vE5Y!vE1[!t0+Y!vEEYO1Q>O!vE5Y!vE/Z!vE1@!vE6!73#/!vE,P!vE+@!vE0Y!tr/!vE&\!vE/!sG0O2SOj!vE0j!vE2!uL2ZO1Q>Q!uL5Z!uL/[!uL1A!uL6!:19'!3&t&!uL%R!uL+A!uL0Z!u'+Z!uL+]!uL/!sG0O2SOk!uL0k!uL/Q!23i-G!v?+!#Rn&!s3$Lp!1|k'!ub4]!ub/^!ub1D!ub6`!ub+]!ub/T!ub+D!ub0]!uA+]!ub+`!ub/!sG0O2SOl!ub0l!ub0!u22^!u2/_!u21E!u2,>|!tt&!sb&!v:'^!v:+!'UA%G!vF'!#U'+E!uD0^!t{+^!uD+a!uD/!sG0O2SO!=3M/O!=3M,!#c5%bp!#c:&_!8~l-H!vF+!uU'a!uU1G!wa6!/i&+!1sV+!uk4a!uk+d!uk-b!uk0H!uk0a!uJ+a!uk+d!uk/!sG0O2SOn!uk0n!uk/!t}-!'#0'!2,;+!t}5b!t}+e!t}-c!t}0I!t}0b!t\+b!t}+e!t}/!sG0O2SOo!t}0o!t}'!wh&f!sg$!tD%!9Hm%!u6%!$/?'!vh'!u67e!u6+h!u6-f!u60L!u60e!tm+e!u6+h!u6/!sG0O2SOp!u60p!u6,!t_7f!t_+i!t_-g!t_0M!t_0f!t>+f!t_+i!t_/!sG0O2SOq!t_0q!t_%!vm&j!se$!tB%!vm$!tp4h!tp+k!tp-i!tp0P!tp0i!tO+i!tp+l!tp/!sG0O2SO!=4~/O!=4~%!$Q&&!#;}0!/jK%!#;}&m!sq+k!#;}2!s]$!tm$!#_K&nO!$EK$12!/s+6!/kM-BjQBkO!#@~5!/l<1Q16QD]QDaO!#|4,!u#1l!u#1n!u#+l!u#5!tt,f{!tH3l!tm-!s>&Ep!,dn3!sE/D!s]:G!s>'!%m'/!,e_2O!#Cx9m!vE/!/mn3m!t=:m!t=4!&?$'2!&XL5!va1n!va0!,Th$!s?'!va730O1O3SOs!#Bd1o!va9!,X:1!va3!sE%!%q{50!uJ3!,Y'2!uJ&!{-&U!s+$!uV0f0!uN/4O1f0!uF84!zw,SOtQ5_!se$!sA$!$qR%Fp!,L,$!2uk&!,tS$!-W4X!yh7X!z}/!yE'!y3&IQE4!z+,O2!z%8!$-:%!,js$4!#;s'!$-:/E0O1SO!-5$%Ou!zL7!zN:!y^+!}H%!-Py&E:!zU,!tf5!&`T-!,gj$!%PR9E6O1SO!:h}%Ov!zu5O2Q!z'9J!w]&!vd1!,Pe$!yH'!vd+@m!z/,!t|4!z+%!$1x&0O1Q@!$xF>30!s],!$1x$!&bR%Ow!z`5!zb,!yi'QOtg02T4SOx!zk$T!sA-1UO2SOyQ7a!sY$!#o\'SQ1!$'1%Q7aO3!#9A'f2f1O3O1SOz!$5z$!s@,1f0!#9<'!se$!$G=$7aO!9Mu%SO{QOz!sF,3f2!sF0g02TP!tC%f0!#}P/!s-%0i3`1y!{q$`i3a1!-a,$!u/'O{pB113`!s+$af!||-Q1U!-5T/!$cF-!%AI$O|!$cF2!2$%-E!'o42O}!$c45!2#r5SO!6CC6!sU+O!%Ls1SP0!-7@/!/@q;!/AU-!/AI-!uN$DiO2SP!'_S,F!0u}+FI!u@2P2!$`A8E!{V+!/v5$P!0zN4P!0zN6P3!uK5!&}S0!+v~$P6!$`>2!/Ry-F!%Nq2P7!$`>5!/Rg6P8!$`>;G!w779!vS'lO2SP!7;\0!~2%!v$,!#yA$P!9$7:!+qF3P<O2SP!%,{1SP>!$`x8G!sd+!#u>$P?!uS5!'2T6P?!uL5!'`=&DnO2SP!'`6,FdO!%Hq;!+:/%PCO2SP!&`Q2P!&`Q0GY!tk5!0MK0G!5Rk1SPG!$DQ%!/GyT!8dD,!0pTV5!1xL0O6SPH!/HgH!u$'!6y^%f!#>x%!0oK3!$DS&!'uz/K!$Tc0KO1p!#LV$!t6$!$?l~!$?lL!tZ%RO4!#7;%7aQOy!7Y-+aQ1S!#@s-!#6S'!280/!#@s75!#@s'j!#@p/!%1b%T!#7D/O2f0!$W]%R!#A4`!%-98!#=[%j!$:9&!#=o,!-2}+!#Iy$!'F\%!#J=+!#K=&S!#M+/l!2^x$l!#>Z'=!#B#+f0O2SPI!#Lt-PI!#Lt$!tw$if!#Bp,f0!t_'fR!t00!#Kb+nO!#N6&n!t8/!sG0O2SPJ!t@0J!#N6%!0B3'l!sm+o!wJ%!2Q$,!sB2SPKQ1X!uU/!#DS+!s`2m!s`'3!%YY+!s5'!sI,!#@<$!s5%!uE+!,ta%PLf0QPLf!#FB/X!sI,!s],!'D|$!so+o!so+!&Q5$!x%$!s[$!sG,O1SP!$7+$!9xG%!,xx&3P!s_$!#C?-SPNf!${l,fqQ1Up!9M&$!t>+@pQ@rQ@sQ@uQ@vQ@xQ@yQ@{Q@}QA2QA4Q!16Y=!07m-!05{/!#7R$gO2SP!0Y;,D!4$g+D!8:Q1SP!3cO0F!#8z5!3cH0F!'r12PR!#=+/!,78$PS!#=+2!07--D!/Md1SP!+6T6!06z5SP!+6T<!#?E%!+6T2P!+6T&AJO2SPX!tf,A!'ud+D!&gt2PY!t_0P!$tF4PZ!#<16;O2SP[!tQ3\!tQ'OO2SP]!tQ-!'C6+D!/gr2P^!w`1!8AV4P_!w`1!%aW2P`!$YT7!$YZ5!$lC>!s1$;|!$ao/PaO4SPb!#<]B!+4;E!%LZA!+52/Pc!$_JY7:Q<5!%Y0r=u!7LQ?=tQ7=O7O7SPd!tGq!'pns=uO!'pA[=t!'pA'SPe!$pwBHl!wO$SPfO8O8SPg!$bC+!7-1M!$bC$!/>_{=v!%Q#$2O2SPhQ16f6Q7JO!5Vc+f6f5O2SPi!7Df&IZ!$$c$SP!2&J%!'o}06f>Q!':g0?Q16QJr!6U{&SPk!sm%Q8!+;C4!s+5!$b$<!/;yV!#V#$F[!#Vc%!$G/+!#Vc,G!#Vc-GO1QF[!#Vc>!,7l-2SPlO1SPm!#=P$P!%M@%!+e5&!uu%n!#B$-!#L/13SPo!t[5WO3SPp!s>'!u0'Q1UO3SPq!s>'E!su8r!t<5!s]$s!um,2NQPlO1!sh,O3SPt!sF-P!sF&D!sF-uQ16Q!,9b$!,978!v<&!s^02SPv!%@~%GE!+l1,P!1$N1!s]$PvQP!1$N/FfQGE!,8U1!#QU%Q!,7X+SPx!z:&F\!ww/!#P|'O2!#PJ6!sF,!#AT%IO1fGfQp+0!#@^$d!+=#$!8bN$!+q'~!+q'M!'p4$!6SZ$o!#C$-!#CR-2SPyQ1U!v1$!%<o-!#Dv%!1&Q2!-1>&XQ1UQ@!+]N2P!1&B53!/035SP!+[M0B!'aA2P!1&3/!-;w%P!1&323!&LF-@!+]&2Q!&'[6!&L75SQ!,3V0E!#>{2Q!v8'@~O2SQ!%94,A!+?l+A!8rK1SQ!%940B!+8;4Q!&'M0B!7kg2Q!1VPH!&Ic$Q!1VP3;!v;-!1U;/!tl$8!wp6=!v;7!+;t0C!1O61SQ:!#CX&?O2SQ;!v;-!+[F+A!%>&2Q!7oA0CX!tF5=!tF1Y!tF3!'=`&DhO2SQ!+\x,D!8x|+F!%AD2Q!1&,0F!8xm3SQA!#Dx0!&1I1SQB!#IZ/!,^|$QC!#IZ2D!wC-P!+<e2Q!7:P1J!#3b%!t[5!+]l0F!wC4!#LW&AKO2SQ!+<S,D!3~#+P!&+s2Q!+<S0P!2jH3SQI!tF0P!%>]2QJ!tF'QO2SQ!&2[,D!/qV+F!#f`2Q!'=<0P!1Zn4Q!'=50!#^p/!sF$N!#I=a!s+/z!5Kf';|!5Kf/QO!5Kf0!'/_34!su7{!sj1!5La0QQ!5L_0!%8+a!6|o%;!s2$=Q5x!+;lh:=Q5TQ:?!srJ!/f[Q[Q7:!#G~=\Q7<!%x;F!'\}~!'\}E!1${E!&#-<\!'\}48a!%,6_!/aR|Xf3!+:`%!#>[$1I!'1S$!#Ir%7Df!26j%7E!%sQ$!']X:!1%_0=!sY$H!']F&!6]2?!#ITp!'0B'GK!#EK%H!#IW6H!#IW-HO1QGK!#IW>H!s],O2SQRO1SQ!5i6%QS!#8%%J!#IW,Q!6t}/!,/^,!3ac$QU!t[5WO3SQV!#IW/!$mU%3SQW!#IW/!su4X!t<5!s]$Y!#IW/Q!,/g+H!s^%!397-P!sF&D!sF-[!v-2!sc,!#}B&1P!tb82SQ!-Ic&!$cI'!,6C3B!s^+!wn,SQ!-Ic&GIQGJO2!w_$SQ^!#J;1HO1QQ]Q!s>'1!,/U'JQPDO2QG!-Xx%Q!-Hf&!,/53!tG$PQG!-Xx6J!,/5,!ud&!ux%O!,[r'w!xZ'!xb,!1K|%SQ!6v#&!t7,GKO3SQa!#dw%GO!6uQ%3I!#KM+O!#KY&!vh0!,=>$Np!$=C%1Y!+=s~!+=sTb6HwinU!%/F$bO!#f~$Rf!6bO;!s^$zQPK!v=$!3H9$Xf!5Xh&!$-`%SQb!$:R/!:Qb,!#L:$QcQ1!:Qe5!#kc%!x<$PyQPM!7Wp'!s@$p+031!:QFB!sy$5!#qg%U!#n5&SQdQ9>!t729?Q1X!tK3!#k$,f1O2QQcO3Q3Sf!#jM/Q!7\A&f3!#NF-!sd+31!8fO&5!u|+!7\10f!:S~%!$4e&=!#O]+!s@0!s731!v1'!sE-f5!v1CUO3f1Q1Xf4!sq&!#P,$!#tK%U!xe/!u:,2!$ij$!#L3/!$+a$Qe!#L32!3,d5!s>$!&&+%!#E60f!#LB5!$+p6Qg!#E=/!s~/!$+p6Qh!#QC/!&F}$Qi!#QC27!ty5!s>$8!ty7!%jy69!ty7k!ty7!sU'!ty5!0T>'>O2SQ!0T>-A!tk3!&Qk,!&sj$Q!6^I3SQ!8JU1!sZ-!#Q,%!5pG4Qq!u%6QpO2SQ!6hO1SQs!#R@G!-=c$Qt!y33!0^s-D!2#62Q!,5Z6!0^a6Q!,5Z<@!w%7w!tj&CXO2SQ!7QK,C!+c_+D!9j31SQy!vg<!#PQ%!5rN4Q{!vg7zO2SQ|!tc3!#X~&FHO2SQ!#Xw,P3!tc+FN!tc2R!'$%8!#^9,!#_}$R!vS5R!8IU6R!vL5R3!#S5/!%1i$R4!#S52G!x8/!#\D2R5!tu1!#_{&!tc5!%k<0F!#t+2R!0gc&P<O2SR!+@G,P!2-45!wd%!#@L2R9!|34R!%kR3!sa%I!sa+!,CE$R!#v94R!%kY6R!1]v4R!,6H&PCO2SR!20P,GY!~69!tF$!,F6$R?O2SR!#XY2RA!zP7!s]$!$xq$R!%t\4RC!t}7BO2SR!#TY2RE!#K0=!#T\H5H!#Sp7Q!2&$0RF!#TZ/!sX2!#T`2!s6+8PO4SRG!5z$2!#TGaJo!&J@+24QDp!vh%H!%eR`7:!tDARHQ78Q!+1J'!#U\a!3-_$!+2@+RI!#TAq6Q7<O7SRJ!sH<9!#y#&RK!#y#~!#y#e!9/dD!#y#<79!#y#+RL!#Uh+b!%[za!/O^Z!}fMHmQ16f5Q:d!'_e%!#Ui$G!#xT&7H!#xT$!#xQ:!/Oc0!7ON$h!#xQ&fB!#4V-!s+8!#Uom!s+$o!$Ph+!#Gm&!81X%!#Q[&!#Gm,!s@0!s73!#Gm+!sE,fL!$<~4!$X;&IQB|!#RD%!,^7%!#W40!5wW-!s3$!,UU$!#W4:K!s],O2SRMO1SR!;B+%RN!#8+-!s$%SRO!#Uv/!1;@03SRP!t[5WO3SRQ!#W4/!%:x%3SRR!#W4/!su4S!t<5!s]$T!#W4/RM!#VO'KO!&D|1!sC&D!sC1!#W-2!vi,!#W-,!t\12SRU!#@}%!%5x'!#W-'K!#W--K!t?02SR!,_v'aQ!,Z0'SRW!#W-1KO1QRVQ!s>'1!#W-'cQRDO2SRXQG!>=d%RU!#W1%!%?k%!sS$H!tJ+PQB|!#W15M!#W1,!ug&!#W1'CoO2!s$5SRY!#V~/!yf&3SRZ!vb-fLO2SR[!{h/!s0&!v`0fGfKfUp+!2gb$1\O!9^d$!'83~!'83P!#Vk'!7<+-0!#Vn/!7;z%!$Cd%!=Sf$R\fmf!$?;xPOQPPQPQQPRQPSQPTQPUQPWQPXQPYQPZQP\QP]QP^QP_Q!$9i?!#7:5!s%%!0\m:?IQOK!&o}+!3S;8jO2SR]!sa,OKO3SR^!7sDEz!+MS7Jj!#By/!'z+-6!sI'k!2Eq2SR_!#BaC!#<>8!&#bE!#A]m!#Cq$!%v=+R`!su`!0\v$!0Xg'SRa!suC!#BvD!vF;!tV@SQ5T!vC,!#FmG!&dq,Rb!#D[t=!#pz=9!#Cpn!v7F!wg-cQ7!&oZ'O7SR!$@&r!&sUr!#F%Ec!#F%>!3Q[%SR!3G5D!%}z|:@Q!%}MR[O8SRfO!%}$9!$AcS!+ToNB!7qcs!#j7'!%K?$!$Ay$!&l4&U!#w9$Xf4f8!%}7$!#Hg$:Hf;!#@p$:I!#HY/Q:Jf!4Sp/@Q!&lX2!%}u%9!&l]2!&lX$Xf7f9!&lX+QOS!sS%:O2SRgQ16fIQ?mO2Q?nQ?n!#INC!s+G!&lAH!/ri_f!%~Y5!%^7$PnQPoQPpQPqQPrQPsQPxQPuQPtQF\!#A\%FO!$@{,!s:&G!sn/!#]X,HfGfIfs!$>G3p+021p+024p+!4JO%aO!#As$!$>[~!$>[Oi3c2H!%pK$c!{8$4Q17QQ!1}b&R\!#p5%!w~+!sF$2m!#qx9!$[6%RhQ1!#qx4!#p+&!#qx$Np!$[m1!#N4+0!#N4&2!#r-G!/s/$iQRh!tA$S!#]o&!$e/&!tX-!#qG&!'8Q$Ri!#Oz/!#oe/!s73!tl,!sE,f3!tlAO2f0!$uv/O|QO}QO~Q!$t>aP1QP2QP4QP5QP6QP7QP8QP9QP:QP>QP@QPAQPBQPEQPFQPG!#`%4!#C2$!#C%+!#@cD!0kB,!#Wt8!w<'UO2!1:T&!s+$!&@w~!&@wF7c!#wD'!x4%!9A_&!s=03Q1T!sN1O2QRiQ!9B7,!#uu'3!sV%!y{-1!y^0!#m&&5!y?'!s7/!y^,!'<g$Rj!sH$f6!%KU32f!%\X,!sf$!+5G$Rk!#pf/!#tx$Rl!#pf2!#tx5!s>$!#tx6Rm!#pu5!#tx6Rn!#pu;!#tx6Ro!#vs/!'i_$Rp!#vs2!0Pc-E!#mO3!,b81!sX$!0PW5SR!1Ih6!sU+!tj5!,bG&QnO2SR!#tF,Q!1sp2DdO2SR!6iQ2R!9?h0A!96F4Rw!t`6A=!tY5x!#v@G!&jd$Ry!xX3@!xX:A!xX7z!xX6!:D,5SR{!xX<B!vl7!ty'DBO2SR!&a',Q!1Oj5!#v5'!1yl%!ts3!&a;0B!+Pq4S!&a46Bo!te4S!-0h&FMO2SS!'SH,R!vR,F!6rA2S3!tN1v!tN5!%'%0F!+Tx2S!%&y0!$4j$S!%&y3I!x$-G!&bX2S!%&y6!:Cr5SS!%&y0G!,~82S!%&j&R9O2SS!%&j,R!%&Q;J!#@p'L!wi8S!+eu0B!7Up3SS!#ul6B~O2SS!$Jh2S!$O,&R?O2SS!$O,,R!+c`9!th$!%rD%SS!#ul2S!#ul0C!8V$4S!2R<6C4O2SS!1BP1SSD!#IQJ!,#zD!#tg%3Q8OO!'uhhO@!#R%&SE!#QqpAY!$l>?Jm!#r=%!#r:~!#r:e!+~xD!#T8<Jm!,]VQ!#Aa$O!:X1&O!&OY~!&OY+B!'>ROXf2QOC!#P6&Q:g!$I9&:h!8#]%SF!$I<:PiO!#PL,=Q!$lZ$!8#K&SG!|]'=!&Pe%!}N1!|e-!&Nye!s+$!7P]+C!,#0&!%{q+!#o[,M!#q8-M!-Fu&!#q8;M!s],O2SSHO1SS!6co%S!%3L&!%{,&!up$J!#oz/M!#6;'!,SV$SK!t[5WO3SSL!#q8/!s]$UO3SSM!#q8/!su4N!t<5!s]$!'-F-NQSH!#Qz'M!#q83S!$H#+M!#q8;!vi,!#q8,!t\12SS!9yb%!'08+!#q8'M!#q8-M!t?02SS!9yb=3NO3SSR!sS%2SSS!&nF+OO1!wc1TO2!x<$SSU!#qs1MO1QSQQSU!#qs1STQSCO2SSVQSS!#qs$S!9yh%!s{%O!#qs,!u,$PQCv!#qs5O!#qs,!t\&W!#qv+SSXQD!'3s3!yF%!#qy0!zO&3SS!&Si&!w'0!#JN%L!v9&!sI&L!tK$!#K8$!s:/2p+!=PP$2jp+01^!,+:~!,+:RpB012x!$D7$YQRk!%<h$<f6QRlQRmQRnQRoQRpQRqQRrQRsQRtQRvQRwQ!#GJ=RyQRzQR{QR|QR}QR~QS0QS1QS2QS3QS4QS5QS6QS7QS8QS9QS:QS;QS<QS>QS?QSAQSBQ!#=}I!%+HC!s+%Pa!$4>2!#p++SS[!#>7C[!#mNd!#kiT:O7SS!8^6<9!$`&%SS]!tJr!$`,r!#jCD!#k^<79!$`,'SS^!#hO/!$1D~!$1D,!zEG2mQC?Q:fQ:iQ<9!#<S7!#<YB!#<SPSJQSKQSLQSMQSNQSOQSYQ!#4]'!&DI'!#4g0fMfLfW!#49~!#49\O!$QL$yf0O1!8;P:!sP$!8;L%n01!$#h$2010!8;f%!#9&%!''V$S_fn!%G/$!5X>%!#d~,2!>X|%QS!'u|0!sC$1!%]H$lp!#\I$f0O!>aS$SS`!#e<:!$}-$SaQ1!#e<5!$V'%!#]#,!$VE/!s73!#]#+!sE,!#eMC!$X?/!t@&!$X?/!$WY61O2QSa!$X?0!%#0%!$X?23!sd13!$X?K!#_;$SbQ!#_>&!$WdT!%#6$!#:/~!#:/I!#f5c!1RQ0!#f5:!vr%U!v$%!#f8~!#f8Q!|M$!$[|14!$[|%7c!x`1!#e{+!s=/3QSbO2Q1Tf6!s<&!0$8%!#fS,!#\x&7O!&o_,!#fS5;!sN&9!|3'!s7/!|R,!sE,!@9p4!z&+!tG$8!sf&8!#IJ$cQQ7QQ8QQ9Q!%&+'!#FE$!/rf$Sd!#dd2!1w<-B!%H?2Se!#dd5?!#\'6!,3l0C!96P2SgQQ;QQ<QQ=QQ>!#c-G!$Wr$Sh!#c-2!%%E-B!;Q/1SSi!#bw5!%%E6S!23_0!26Y/!sF$!#j=&BpO2SS!#j6,B!:v%+B!#fK2S!#ix0Cf!tF5!#iq0C!#a%3!#ib&BwO2SS!#i[,Bx!tF,!-I:2S!#iT0C!1213SS!#iM0C!12%1SSs!#bI/!$UD$St!#bI2M!wC/!/Aw2Su!#bI5!:j;6S!$^e0C!8/N1SS!$^V'0O2SS!$^V-!tM,C!-jW2S!$^V0C!:${4S!'Jd0C!-lN2S!3g4&C5O2SS!%mK,C6!tF,!,s{2S!%mD0D!'HQ4S!%m=0D!-kl2T0!#C5:!#C>8!s%2!$<p1!$<e-?I!$=?BkO2ST1!sa,?H!+-p5!'4q9!3\7$!$Xr59!s64?NO!,713!+-J99QMy!+Z_,!s+/:6!+/9/T2!,d_/5!$Ytm!+'u'!$Yn%T3Q8V!-B:L!#J59!tAG5O2ST4Q78QT!%0X'7@O!%0]fT4!u5K!#b}D!7WL+T5!su`!,g?$!vxL!#hoD!wBXSQ5T!tS/!vkE!++CM!#jQTA!#jQ?!#hQS!$=c<<2!4hm,!u@s!+2HV!1u\?!#kMD!4gH<JmQ?\!u\I!yX]!,p='!sSA!3hJ$!$Fk-T6!|Sc!~>/ST!uZ~!3jQ+T8!tdG!u]09!#oiHOA!%wz08!s$9!+/g~!+/gEB!95Kl1!%+@&8f!5=I&Xf5f9O2ST:f!,@v$f9!#ps$IQ1U!s@%;!$Am$;O2ST<!s2$Q1P!-O;$!+/-%!%^[&<f:O2ST=fAO!#kR$X!4`C$ST>!$B|-6QDT!,E\&O!$CM+!1uy'!4b>'I!@X3$ST!0^:'Q16f!696$X!1tr$ST@f!,3O&!+0m$=f>O2STA!s5$!#M:$=Q1P!+0y$STB!1vz$!$>$-!s+e!$CjH!+1,_!s+$!$C|2M4QM0QLIQLHQLGQ!,9^$!+#K9B!s3'!#o@$!&gC$TC!'vo&e!'zH,TD!#n]1QO1QTCQ!s>'1!'r\&Ne!'~z1!&kZ%!'zX,STEQNMQNL!#m]/Q!+if$3STFQ1IfPQ27O2f!'s|,!tG-!s:%!&id'!'~}0!#R&%P!#n/$R!sg,!#n/'!s:/2fGfOfSf}f[p!9/A&_p+02np+!=Pb$!<If$>p+02kO!#U|$!#V`~!#V`P!9wT'Sc!#nM$Df9!#T:/SdQSeQSfQ!#RiIShQSiQSjQSkQSlQSmQSnQSoQSpQSqQSrQSsQStQSuQSvQSwQSxQSyQSzQS{QS|QS}QS~QT!#47K!#nPI!#In%O!#nV/!,[,9O4STG!#HSBP!:6}`!$-=$!$yW+TH!su+!%o,$!$%m~!$%mU6Q=vQ5eO2Q8p!$%q+7O!$%q&8!}N%!-_s;!$%q0>Q!$%q$!#7&%STJ!sm%Q1If5!'Rc$T!$7v1!#5tQ!#lMP!#5J8L!s+$!+0d&T!$U6&TF!#3Y-!#3O+!#3E&fP!#3[+fO!~t$!~j&!%E4~!%E4RO2!~],!#loF!sT$!$me71!$me<31f1O2STLfof1!$O1~!$O1J!{V;!{_=!#WL6!'dX+!sB+R^!#Vx<!$l;\!#3H>!-qE%!2@/'5Z!#J>D!$jof!$iTD!$g+D!$dm~!$dmC!#JHE!$o8+TM!57X%!t9&!$ds6!$dq~!$dq{1Xf2!#vj'QDPQ1Xf3f7!5%P%!#8/$F!#I6$6Q!9VO$!#7v'Q:Cf!12x,Q!,ft'16Q?kfH!$d3$OS!#G$~!#G$'!$clflp!%%#&!#:p%1IQG!/e`,O!$;X3I!$;X-IO1QG!=?z>!/dZ/2STNO1ST!8K7%TO!$Kb+!#F_+!9U5/!%A<13STQ!t[5WO3ST!9U5/!s]%UO3ST!9U5/!su5T!t<5!s]$UQ16Q!/e78!uN&!#Ir'!uP&V!$:4+!/iY$IO2STWQ!/e2+T!/e26TVQT!/e2/G[QTW!/db1!&'j%Q!/cp+ST!$8X&2PQTN!t[03STZ!sC'N!sC&E!sC-[QG!>XH%3H!sB/!s:&!'HD'!%'x,K!$h|%u!,hT$Wp!&rH%1Zp+!=+Q%6p+02[p+02cO!#=f$!$hz~!$hzOp!$&t1S!%_/&TL!$ht4!$&X%!&I-+!&g\,3!v9+!s0$!$RR&!sG0O2ST!'VS/T\O2ST]O6!@X;$U1ST!=$P%3!+Wc'!s0%!#>w$!t$/!+xu'!%X1%T_f0O!5=?$0g02VI!ttET\QT]QPzQP{QP|QP}QP~QQ0QQ1QQ2QQ3QQ4QQ5Q!%~m=!#M&-!#Lv-Q?QQ@QQAQQBQQCQQDQQEQQFQQGQQHQQIQQJQQKQQLQQMQQN!92r33J!&SV0J!#NE$bO!&SV~!&SVQ!vW~!vWL!#:}D!#Oq2!;TvD?!'}EC!;Q]EB!#aPH!#?@$!+2r'75O3ST`!#a^/!+1+SB!#ONm!'kl%STa!8zi&!$L>,=!-#;%Tb!#NT9!#=B6!#NBPQTQQUQQVQQWQQXQQYQQ`QQa!#7I-!|=+!s:%GO1fRp!%l&+>ST!v[%!|B~!|B~!|B~!|B=!|E6!&M_D!{NA!4TJ0!#I=C!}9D!$GVD!$E?-!#uV?;Q17QT`!}3&d!tw0!#ka_!#YisI!3R_%?!9\r%Q8o!$\W&8p!%~j@8!-];48!-]2/1PQ1!/:J%!s&$6!#Y`Y!~>t!%zp&!~H8J!~J0!-YX~!-YXR!#?<~!#?<J!/_'6!%~_+STe!s5,p+02Z!#?D~!#?D~!#?D~!#?D6!}R7!-D]42!s/&OJQ;{O3STf!#[g%STg!,;w:g01LiSTh!s1%RWSTiQ1!3@,%TjQ:2!8aM2cO2STk!sl'!+Bg&!sg$QTjQOJO3STl!s7,!,<s&O3!$5a2Tg!#]>-!%KP>8Qf3QOL!$3\F!#\JD!#Aw:!#|II!#Aq$74Q75!+Me$!%Dv'O8ST!-q[`!%f-$!#:SK!,-c,!uK;!$,F8!%f-?!s@;!$Z~URc!;+E~!;+E;!#c7@X!8e=0Tn!t/<!%I,>!%HQEa!w'>!$2S&!v1C!8eFE!ygB!0RA/To!suD!uC:c!#fXG!+GJJ!|S%T`!s/&=s!|\$O3Q!3M6'1>!-zB$TpO2!$-D=!#tN~!#tN,B!%jzW17Q<:QC?!#\;$!;&7$!#@u+Q7H!#`60f5O2QTK!#B1&Q:F!,7'$!#d#&!#B<'Q:Cf!6y@,!#B`%>!#aS'f9f6O3Q!2<P,!+I4/!2<P$I!;&P':KQI[Q16fFQ:D!%Ip%XQ1=Q1=!+Hz$Q1=f<!4Ef$QTp!#C,?!s+G!#v3m!s+$!%lg+Te!#Cf0YQQ_QQ[QQZQQa!#_B%H!#CU'H!#C_-!#Cs-!#@1&ftp+03!#OD$!:2F$!#C}$p+!=ds%5p!6lw&bO!#@F$!#@X~!#@XL!#^u%~Q2!#^0$!s4$!#bb$=f!7B;'=QEUQT_O2STqO2STr!xX$QEVQ2!'6_$PQT_!#^0-!$ul,Ts!#^`+!y]$3!|+$i!#E\~!#E\K1!#P_7!0,&-!#4JD!5%9&TtQ!:Sh&QTd!s:$!#=4'!#4%D!~g'!$6k%f!4}T,!w$&1!/a_&Tuf!w%0O3!|9/!'29'!#KT/O!7Ct~!7CtQ!$9H,!#e^+!uc2T\!#eq-!ub/!'27&!#eB/!z+,v!{$/!%:D2!,_#'!$g^%TwO!1,Y-!%8z,!sF&xQT!&Hh%STy!sJ$!|8%xO2STzQ2Uf!;r6%!'I-'!{D'!'Pl4!sg%Tzf0!sM4EV!sM/!/Se+!ub'!tp%!|s$!}7%{O!3w</Tz!sX+!%PM~!%PMJ!|da!#XC'!|Y%!<g5'!#XR$|QT`!#J=$VQT|!|o\PQTuQ1=Q6EQTuO2O2Q6E!|V:K!#8U-!|V~!|V[T{QEUO3!&Gf%!#NM$}!{i'1Q21O3ST~QT~!ur,!{w+!1zh+7!{W$U0Q1=QEaQU!<ge$EaO3g01H\SU1!#O^$I:SU2Q21g01IYSU3g01J8SU!$p[&!1qX1SU5QU4QU4!|h,!s>&6QU!<43$U7O2SU8QU8Q!t#$QU6O2g01JWSU9!w{%pB113`!x/'!s5&f0QU3Q!tG+!1pX+!&En$U:!tG3!%PD$U!40-$1i3d1fpB013d!tF%O1SU;QU;!&KN&!tD'U;O2SU<O6Q!t]'QU;QU7QU6f0O6O6i3e2!9$_$!+Rh$!$3;$!wi$!s0-!#4<+T_O2QTr!u[$;XSU=!s;%QTq!$37~!$37b!wD+!#nt~!#ntfxQ5TQ!#nf'SU>!#ni~012[SU?!vSE!#nc/UQ!#nUzSU@f0QTPQTQQTRQTSQTTQ!$%L$T[!s+$ZQ16QGSQT!5-h%SUA!$#>+!$&F/!#5K+fS!#~w+!2m7~!2m7R!$<O~!$<Oe!|A_!#Uf:7!'<8u!#Un@4!#Un0UB!&qH?!#pxB!7u;/UC!&qu~!&qulUBO!%8n[UC!&qu4!#4oE!#A2%A!#a{&5!=%D$UD!,8u,!#|p~!&rXP6f3!$MB$!#W5$B_!/nd$6QDs!$]x%!#Vw$8!#r^2!4FJ0<Q16QC?!$<Y&!#6&%!#Hh&f3O2SUE!#ri$!+-j%!#6Bv!s+$n!#6E7!#6&%!'7h2!&lB%!#6A+!#V3+!#6K&!$6=1O!<s<$!$6%~!$6%L5O6!#T|%1UO2g02WdQEVO1O6Q2UQTv!#Tn-g02XE!s:0!#@C~!#@C~!#@CB!%GzD!#@CP!#6-V!#@Z$t!#LT'!sS?Tt!$l11O!$HzV!#~Vo2m!#A'&6!~&+!5V-/U!@dw%U!@dw3!~-n!~$?!#A+>!}i3!#A/~!#A/R1!&24'If0!#X-1!#Xy'2O2f5f1QQeQQfQQgQQhQQiQQjQQkQQlQQmQQoQQqQ!&jp=QtQQuQQvQQwQQxQQyQQ{QQ}QQ~QR0QR2QR3QR4QR5QR6QR7QR8QR:QR<QR=QR>QRAQRCQ!&`e<!#9:,!'6=A!%,I%2Q;|!%,f$!,F'F!}&:!,D]G!#<g+!#`W+!#@8D!'XrD!#@ZPL|!#BM?Lz!#Ax~!#AxlL|!#Ax\Lz!#Ax5!xH<Hl!$500!'W~~!{<H!}^0f!}V2QPhQSFQSGQ16Q<7Q:h!$4I~!$4I'ROQRPQRQQRRQRSQRTQRYQR!%TL&!&T`/!s:&J!$Op%!&Tj-!%TL~!%TLW!$OS&O4O6QTs!'t9,T]g02YcSUGQT\!#n8~!#n8KU?QU@Q!$CF~!$CFRO2O6O<f!4^f$!$Qb'!$RZ1!$Q&'T\fW!/jP%IQT_fXO!%lh+fX!#rj-SUH!$RL+!#J%%5Q17Q!s>03Q1I!#sW%UH!#s812O!+JE%35!sU$!#;1$!>}K%!#;C'3!zu+6O1O2fZ!t`/[!#cm0!$^A&7!t`2!s>/!t`%b!t`$I!t`&4!t`/!t&'\!#c`0J!sj&8!t&2!s>/!t&%l!t&$J!t&&5!~s+!ub%9!sS$!uF%!ub'Pf!w^'!2FR%l!s2-!@ph'Pf!#w3&!3]T$UK!sO&!6Y@'?G!tI$K!tI&8!tI+!#nu%!1;D&9O!1;D&!%Pd$U!>$,$!0Do,!=KM%012iSUM!sf&CIQUMfgQULfh!0Mw'9O1fLO6Q16Q?|Q1X!s=,QBG!tK$2Dp+03=!t=$!uN$p!+Tj&`!,92$!$bq'{Q!2Gg$:O2SUNQ!/ml-!2Gm+!',C$U!?$8-!yB'!2M&+!'+U$UPO1Q2I!ul&:O1!uO$SUQO2QQr!v:$!$`:$!#FG&U!'s@%UQ!#fT%UP!y,0UOQU!&jb%1PQUN!sl$!s1$O!&-Y&!2&:%!s]-!uR+{!ws%2SUR!uR0!2H{+!xG&S!uR6!5Uy+!2>n$UT!uR/;O1QE~O2SUUO2QRu!uR7U!uR&!&-g&UT!uR1SQUR!uR,R!sl$!s1$SQF0O!}h1?!tW$!xA$!+Yq,F5!uN0!2@q+!2HR'!uK2!2DH1!uH/!3@}'2QDe!uE6!sO+>O1QF<O2SU!-_i%UV!#xo2!2CH+A!~H4!t|+!2?R+!w#&WQ1{Q!2?{$>O2SUX!v;,XQAA!v;&!1Lh6!t4-!t8+!u-4?O1QAGO2SU!''=%UY!u-3?!u-+B!u-=!2@r+!#N<%Z!u-$!wc$?O2SU[!u-,[QAE!u-&ZQF=!xA0C!ss$p!2Bk$f0!u$6A!2:x$2SU!/km%U\!u$3!2;_1!u$9E!u$+!+$e$U]!u$$K!s8%2SU^!u$,^QDC!u$&]QFJ!sw9F!sw+!%\c$U_!&#57!88o$3CO2SU`!t1,`QQ|!t1&_QAP!v1-!sy$F!uD%!#7R%!tB+H!tB+!+@h$FP!sx+F!2pX&Bp!ss%!{z-I!s]+!'m7$F!{B$Q5fQBq!%^}/!#\l$!%^z1!&>$-F!/8%?!#Cy&!%Wr2!&:O5!sR+O2SUa!%X%0!%YF&!/:;/C!'dD+D!-pr>F!3jA@F!/7=9Ep!%]W&!%cr2!%]T-!u2&!s>$!&=Y%!v+=!sL$O!v+BI!=C_9!{B'M!{B+P!t>%!tm-!sJ'!0_E1SU!/?j5!sP%!/UW+!+{R$Uc!u9A!s^'!-7~+!-=8$Ud!xQFUdO2SU!'nK1!%fDGS!zE7!1,x5!s>$U!wNC!sL$V!zTN!+wg$Uf!w`8G0!ti/J}!w15!&J@'!0To$UgO2SU!={x>J!7MeFJCO2SU!2/68G6O!/CM5!1yT,!0-W$Uj!y-6!sP$!/P%+!-2]$UkO2SUl!y1B!sa$!/P@+!+rm$Um!y1GmO2SU!5GE9!tV,!%go2]!xq-MB!tl?!sU$_!xbI!sR'O2SU!>5u8G9!}-8!/S31SUp!}-;!1Mw+!-}g$Uq!}-I!1N,+!+q_$U!/BwFUrO2SUs!u@9!7Z]2!#>}'!t/&!/Bh=!-5+%UuO2SU!/BhI!-6[%U!/BhFUwO2SU!=K`I!#{Z{!$P?F!$jtO6B!#v]~!#v]V!6dU$@Q!'i|$!#v]%7E!#v]@!'i|0<!sY$H!#v]1UEO2SUy!y//!x:-!#vHh!#Bd$HV!%-+%!+|#+!#L`$G!s;&!%3#+aO1QHV!%3#>a!s],O2SUzO1SU{O2SU|Q1IQU{!{1/!uf'!t<%Fp!1Sw33!tX5WO3SU!$;M&!u,+!%2E$U!$;Q'E!sr>F!sZ0V!-`@,2NQU!3]z'!u8$!&GS0U!3]z'!sC-!&GS2!vc,!&GS,!1VF2V!#Z[&!7#o'!%4E'a!%4E-a!t?02SV!2eY>!7xm$3aO2SV!9S~+3!7tb'!sj'4O2!x3$SV!3Y91!t=$V2QV!3Y92V4QUxO2QV3!%4x$V!#\`&!sx$!zq&H!u#+PQHV!&GM5cO1O1SV6!t\/!$J?,N{O2!s$1SV7!y7/!t/+HV!#X|$!#~+0!/6e%:p!w63!sF,p+!?JO$3>p+022!#~+~!#~+Ri3!=A5&8pB213fi3!=A5&9!s7$gO2QBs!#Ca/!#Jk$!#Ca1!'Ez%XQ1UQ!#J'/!#CR8L!#CRM!&a9%!#;Q/FkQFnQFpQFr!#Iu/MO!#Iu5!55Q-I!#AH?!sU$P!tjI!sR'!tj4!t^%Ub!tW/U!1]w+Ue!#>uF!%Rq+!-R8$V!5WTFV8!t[5!#HzET!x?7U!x?/f!x?DW!x?N!/I1$V!>=68J}!vV0!-J^+U!#Qn>H>!tL@K4!wj9j!t:0!0?Z+U!>]/>H!>0_FHHO2SV!>o79!xF$!/E02!s;$!/E0-U!>AW?!#Ea&!tZ@G!4D78U!>}~/U!&4G+U!5#v>HX!unGX!{v;!5&k/U!0A2+U!;M_>Ha!tBGaO2SV!6lr1!#B&=!#B?B!s%4!&07=;zO3SV<O3SV=!&0=7!'F}-!sS%>!&05[T2!&/,/V?!&/~?Mx!&/y2!/83$!sf,@!&/UG!s=9D!5a&C!$?~K5Y!&0E+:<O1SVAO2SVB!+8`5!syB78!4te+SVC!#I&$!tt^!-Ti'DO!$|b$O!'duJ!&/CgVB!uB+D!$'Yq!<8UV!&,=?!uD?VB!%~~/!$+'B!4{p<VDQ!=#?&!v}DO!w<U!%E:$!w<+!uKG!&$s-V!&uZt8iO!&2/U!4~PV<2!4}:/SVF!uCq!7p\<?]!s@<!7o;;?_!&22E?!&vY>?!'im&VG!~&D!&0rC!&0ED!&/#J!$R3$!-VM+!%#a5!&-}~!&-}YB!4<W,B013!tX$3!tX$3:!#<xn!#^60!%v5%VH!#?1$f!5<L21I!-bu$9O2Q1P!1z0%V!&vI%1U!'mA$Xf6f:O2SVJ!#Y-%!=+86;f7O2SV!:,N'Q!%$]&T<!%$]'!7jy'!sV$9O2SVL!CEg$6Q1Xf9f;O2SVMQ!4~y/?i!4~d0!tP$JQ16fKQ!7k/+T=!tG/N!tG$>fO!s9&!4~>$<f=!/9z';QT!#e21!s+\!%%kB!&/nwpB!7j>>!#\1'I!7Ml%3!,W3+!#ZW,b!#\1-bO1QIE!#\1>b!s],O2SVNO1SV!%h2%V!%h2&!6q&%O!#\-2!20U03!tU5!0|q2b!#[O%!#\$/!sl:F!sW1!#[%0!21w2V!%|+&!,X-'!#[%'b!#[%-b!#[%'!uf&!&{V>cO3SVR!sS%2SV!&{V,d!#[+'!sm&TO2!w-$SV!&{V2bO1QVQQV!&{V2VTQV;O2QV!&{S%V!&{S&!sx$O!#[+,!u&$PQIE!#[+5d!#[+$V!t\/!$~E-!#p;0d!vT3WO2SVXO!#[N1!%j<,VN!vO03!#`J+V!%j9+!s@$SVZ!#\%/!z8&3!zr3!#c}H!zr,!#cQ1!zI;a!y[2U}Q!#c#;!sH%V0QKH!#]X-!yo,:!s0+!vU5QV;!xv7!uM&{Q!yG%aO2fFfJp+01Ofl!$Rc'0p!$2'%!%le$Lp!-0D%3<OTpB!&7H~!&7HP213!s8$3!s8%RQ1XQ1{Q!2]z$GO!$'&0J!u{+!+8Z$PD!wd%!$@N&!$Uf+!%rL$V[fu!,Sa'!#:t$Gp!#_2/!s5'QG_O2!&p+,!yM,GaQ!'ww$!$5;'B~!$4}-!'v^%2SV\O2QD!,k$,!tC+V!$0d%V\QS=!u$%!sA$Gc!'xl$1IQGbQR!|++!zr-!#325MO3SV]p+03LO2SV^!v@0N!v@+!&a_$V!?oe,C0!u-/LO1QB}O2SV`O2QFm!u-7!/m_%V!8v4&C!Co--IQV_QV!$20+V^!sl$!s1$_QS@O2SVa!|N1{Q!'1k$!u/$bQSV!$9Y,IfQ1PQId!t~-!$9,/N!2S:%O2QGn!t{6!sO+!0Xr&SV!#aI%VcQC}!w=/fQ1{Q!1ec$OO2SVd!u:,d!#wy0:p!'4v'VeO2SVfO2QGg!u|-!tM4P!00;%SV!#_@%VgQD!vT/NUQN!#AX%NKQNY!v?-IxQNA!$7J9RO!/}+0!#c<%hO2SV!$1m%Vi!#|B2!/;G+TO!$7\;U!yJ+!$-7$Vj!1_7%!v1$I}QH3!xE&jQDK!sj9!90H'!tf'kQJ!#9Q&PQJ2QH6!sj&kQJ0O2SVl!y,/!1]3$TO!~M1W!s{+!-%L$VmQJ4O2SVn!$7[&J{QJ!9b$%K0QK1!$G8+!/F'8YO3SVop+03XO2QU!v[$p!sV$5!'aC%!tM-!;b{'!/8w%Vq!#~-5!0&Z%SVrO2SVsO3pB0!<9M$[8QVp!sw0Z!sw+!0,p%!st4!0+{%SVtO2SVuO2g02[XSVv!vI&VpQVuO3SVwQ1YQVw!sm$!sD+!uk:ZO3SVx!u>%2SVyQUiO2QVsO3SVz!sn$zO1QK8f0!s'$!u7$!&G\'K8O1Q6R!t0A\O3SV{!v,%2SV|QJEO2SV}!ut0]!ut+!$08$V!:M?&G:O2SW0O2SW1!1hu-!sx%ZO2SW!/@$&!2__1^O1O1SW3!s~/!s{';O2SW4O2SW5f!/@\'fDQV}p+01OO6!sv6]!sv%!#tx&!-#N$W7QW0O2QV}!2d6?]O3SW8!uz'W!%3B$!2d6&!t51_!t5%!3sT&!$2m$W;QG<O2!s'$!t}+C!w8&!t#%\O2SW<QHBO2SW=p+01P!,'E$W=Q1PQW5QW4O!>gM$\8SW>Q2FQ!t4+!$3@$W?QW;!ti$!&5{&1g02\]SW@f!'kE$=w!#K`$SWA!4wb%2QW@f!',i$W!+<e%QWBQ7!4eV%g02];!,a3%1!,a38h1!-f$$!&NP$ySWC!tQ&WApB1!s>$1!s>$Df0!vH0`!vH%!4vm&!,~}$WF!uO$E!uO1Gg02]^SWHQWFQW@QWGO1SWIQG>!vG$!~v,2=QWGQG>O2!s'%1!2gE1!tG$a!tG%!9>u%!$4&%WK!ys&UtO2SWLO2!yp,!#rN/!tv&M!#rQ2!0`~+UQM!2?M2WN!#rT5!=v46W!2Z30!1d]/!sF$!0-J'!y?$!0-J-!66[+K!50o1SW!6}I0J!29^4WS!tF0M!tF4T!#xx/!#Kv$WU!#x{2!/B~-!#x8-!#JG$W!,%>2W!;X-1!sR$!/C86W!;X-0L!0/W2W!1:,-:p!/Eu/!,}9$WZO2SW[!$9|5!2RF/O2SW!1:,6:p!/C>/!043$W]O!'^Z2W!,K00!sa+!1f?+!,|~$W_!uZ5!;WG6W_O2SW!$IV1SWb!#z9G!t9&c!zi3j!wl5!s>$!04`$W!0_@1SWe!z{6!7:W6W!',f0L!''e2Wg!tm&MUO2SW!',;,La!t_2LbO2SW!/P_2W!+dd0Lc!tQ5!+d]0L!:1T2W!+dN&M]O2SW!+dN,Lf!tQ3gO2SW!'-j2W!+d?0L!:0T4W!1:a0L!2]m2Wq!#zh-!03X%Wr!#zk1!/l@&!t_$L!7f<2W!/O~0!sX%!7976W!/P,0L!$MD1SW!7lj&MkO2SW!7lc,Ln!v-3oO2SW!1;U2W!/P,0L!+g54W!7lN0L!1=^2W!6:0&MsO2SW!6:0,Ls!tQ3tO2SW!6aI1SW!'+90L!<7F3SW!'+90L!'-y2X0!#e=R!s%+!#<^&!s%:!'+,8!DI+$kO1SX1O1SX2O2SX!%vp&T1QV<O3SX4!/:1T?M!8m&/!&af-!2I:6!s+/:!8la/SX5f:Q?O!'+A3:6!'++>SX6!#{X~!#{XKAX!#{EW!%w{,!#{BD!,o\V!1?o-:<O2SX7Q?XO3SX8!1?j+IS!%Xn$X9!t\'!&zE`ISQ5TQX7!#|kI!1mIaX8Q!2HV4!uF%:!s-&;!tXJ!toF!#tP8!#|uvX8!vd$9!#|u0!$%X`!$$7$!3Ka+X<!#y,p!5{<Y!#{_=!uD@U!$$7O!#|<<X<!#|<'!v-C!8oxrAYQ?\!#~tV!#|vV<2Q?_!vG/!u@o!#}V<?!&$1;!8lW<?c!#~qE!8l59MO6SX=!vq?!s^9NO6SX>!v:I!$#L~!$#L2!2Vh$!#4t'!$#<$SX?!$#I+SX@!$#X~!8lXhp!$#^@B013;i3i5__p1!sA%ii3j!s5$!sJ%j!#AeU!s%%Q!#Ak@!$$61!$YM%X!'0O%!#D&-!#]Q%L6!#US$!/d3$SXAf!#gj$!<{|+IQ2=!$$Q%XB!+M3$IQ1XQOT!s`&6!&E$&SX!#SO$!=@$$SXDQ!0:Z3QTBQI]!#eI&!t1'Xf9f?O2SX!7I$&!6$L&!$$@+If@!6r2&!#e?%!8ki%Xf:f@O2SXFfI!#e[/!#\s%fAO2SX!sh$A!%H,%!$%e+!D`]$XHfL!s]&X!0;Y$SXIQ!8m@-QXG!$%+&!sg,fQQ16fRQ16fSQ16fTQ1If?!&j@/16!:mA%Xf=f?O2fV!tq8!u6$J!u[$!6%R&XK!st%@O2QXK!#Z%$f>f?O!#g2$=f@!sv$!-5C0!s+q!$&`Y!8m~~!8m~-!s+$i!s+$jf!2$z5!1'D%X!;e^%!1+>$!sM$!#{>+47!#{>,!s3$X!;e^>4!s]-O2SXMO1SX!%/F%XN!tE/!s$%SX!+s&/!0~-$!sK+3SXP!t[5WO3SX!+s&/!s]%UO3SX!+s&/!su5S!t<5!s]$T!uF'P!s`82SX!+r-%!s5%Q!$'D,!sQ$!$'D&!s^%!vl,SXV!$'D<4!@`I$47O2SXW!#b$1!t7$1SXX!vo1YQLvO2SXZO2!wP$SX!4qD1!wj%VQX!4qD2XZ!sa$QX!&mT%X!+rv%!t$'!5z2%1H!u=+PQX!48;&XY!$'9;49!vI3]O2SX!8PD%SX!7o{'SX!=B$'PQXM!vG03SX!=B$&2N!sC&E!sC-!7T2'!tl+XLO3SX!7~K$IQ!{&+6!{&76!{&/6!{&D6!s],O2SXdO1SXeO2SXf!t9$e!{,7g!yo06!z63h!t^5!{,$i!{,06!zN+j!{,0!su4k!t<5!s]$l!to$Z!xR$SX!@<|'!#x\+!vY'2SX!#Yy%Xn!#bh1!{a5oO2SX!:xo$X!,wY&XW!yj&!zt+XoO1Q!s|%!#tM-!sy'!se%!%;i%SXs!s@&6!xX/QXr!t#$!tU,!yw5Q2FQ!{{+!wh&tQLvQXYf:fLfPf]fJp+03_p!0H[&lp+02Ep+03Tp!:Cf&ap!+^M%3QO[pB!$-V~!$-VZQ2=QWIQG>O2g02_:SXu!#n?&O6O5O!-Bi%QWCQWDf0QWGQWFQWH!s/$@QWFO1SXv!#o-8F!#o-9!#nw'!#nH$XwQ!#nl1WMQWNQWOQWPQWQQWRQWSQWTQWUQWWQWXQWYQW[QW^QW`Q!#gq=WcQWeQWfQWgQWhQWjQWkQWlQWmQWoQWpQWqQWrQWsQWtQWuQWvQWxQWyQWzQW{QW}QW~Q!#_A~!#_A%X4!#^e:!#\|D!#ZcV!#ZJ$!#Iv+6!#YH~!#Z^+8!#Y+~!#Y+~T!vJ-!#Y+2X@!#M;~!#M;~!#M;+!s+$!8<4$!#M%{!#7x$L4!#G^%!9:L$Xx!s,%y!#LY-8rQ1IQXBQ1P!=b]$!#LZ%!$Ml2QOTQX!7cd'!#L3+7!=e$$@Q!6M`9>!98x2!=dR&8f>O2!=dO9?O2SXzQ1If?!#J:'{!#L0%T=fJ!sW%!'W|$!$N9'QXzfM!t:/!tb$OQ!9:<&!#L$%!'Ws0S!so$@f!%LU&DSQ!'Wa%XQ2=!$Nf%!vc%>f=O2f!+_90!#K7~!#K7~!#K7ZXOQXPQXQQXRQXSQXTQX`QXaQXbQXcQXgQXhQXiQXjQXkQXlQXmQXqQ!#>Y]XYQLvQXtfLf]fK!#>CPY!~p$!#>C~!#>C[Xv!#=?$Xu!#=O&!#>>-O4i3k4Hup1!sX$ki3l4Hlo!s4%l!#G{&FQ!$3d'!$5\$X|QW7O3SX}eQX}g02_^Q!$5#'!2GX+[O1!#>x%MBQ17!#E$+!$/j,Q!$FO'!D8P%O!$-Z6!$3t$X~!#~o2!%>6-K!-d&2Y!$z06!<W;6Y!-5=0M!3C82Y!0GK'DO2SY!-5=,I!71Q+N!+'D2Y!-5=0K!-+C4Y!$z,1!,Vh2Y6!$-Z/!%>`$Y7!$-Z2a!u{-M!-k92Y!-4}1!$/4&!t[5!3Is6!$/c,SY!3Iz2Y;!$-Z2!$PR02SY<O2SY=!$-Z5!$WG+!/-x$Y!2rc2WZ!#5U2SY!2t^0W\!u:5!-i%6W\O!$yr1SYA!$,}G!$0E$Y!;Cb2!2l@%!w7&!7+i1SY!;CS53j!w77!;CS;!2FG%Y!zF4!-5'&KVO2SY!-5',M!2Gt+M!+lg2Y!-5'0L!$|&3SYI!tX6LaO2SY!$6,2YK!tQ'`O2SYL!tQ-!3gt+M!3L'2Y!1@R0L!+474Y!1@K6LfO2SY!1@D2YP!$,}/!,&{$YQ!$,}21!wk/!-6o2Y!87Q1!sX$!8s{6YS!wk7!sU'O2SYT!tm3U!v@'oO2SY!<j6,M!-_I+M!+:y2Y!$9#0L!+614Y!<j$6LnO2SY!->@2YZ!tQ'yO2SY!$8j,M!%KO+M!#4^3!1A80L!1:d4Y!1rA6LsO2SY!1rA2Y_!#D~J!&&o8!0?<,8Q!-\E/Y`O!&&r[yQHlO7SYa!#Le_!'gL$!#{c+Y!'YrC!-Z|D!-Xe,YaO8O8SYcO!'h?~!'h?Z1}Q=v!'h?$TIQ!'gI$<:!&#:\!&p2SSYd!#h^7!#bh$Ye!#^M%!,|M%!#`Z05!#`Z-5O1QYe!#`Z>5!s],O2SYfO1SYgO2SYhQ1IQYg!tH/!s$%SYi!#_D/!1q103SYj!t^5WO3SYk!#`Z/5!#_{&Yl!#`Z/!su4m!t<5!s]$n!up,2NQYf!#G4'!+J`$!sC,P!sC&D!sC1!%I~1!vl-!#i],!1s^2Y!:OP%4!#lz'!#i]'!5WR-45!t?02SYp!#i]=!5WR$45O2SYq!$TF'!#I<$!wc/rO2!x<$SYs!#iJ1!xV$pQ!s>'1!#iJ&YrQY^O2QYq!#iJ$Y!:Pj%!sx%O!#iG,!5W5%Y!8eN$!$mx/!ub$1SYt!t\/!#ie<7!vQ3uO2SY!;{Y%SY!-5w1SY!>z?'!tV+YeO3SYy!#L;%!1,B+!wS0QYe!t^,fZp!2B;%!-27$F!=rr~!=rrT!#Ku,!vK$g01@]SYzQW!#<O%{g01A=SY!;?`%3^O1QX~QY0QY1QY2QY3QY4QY5QY6QY7QY8QY9QY;QY=QY?QY@Q!#Ct=YBQYCQYDQYFQYGQYHQYIQYKQYLQYMQYNQYPQYQQYRQYSQYUQYVQYWQYXQYZQY[QY\QY]QY_!#6%%!#:i2!/,B-z!&86EQSY}!'W,0!x;$!'W,+47!$ZU$OO!3vo~!3voR!x1-O2SY~O6!#O\>!#O1$Z!1v|+3\!#O_1!xK~!xKZ!#@WW!+$<D!#?nD!+#g,!#>N~!#>N2QYdf0QYiQYjQYkQYlQYmQYnQYxQ!#4%L4O1fj!#4%~!#4%nY{QY~O6!//F+!#Ws6!7rI1!sB$7!sU0!Dc}$3!{/%f0!&4R+!/eS'!$_|%Z1fo!t92]O1QZ1O3fdQOx!sy0!sm,]!sm+`O1O2f0O4O1i3m3Hzl!u@$m!s+/O!+#4,i3n1sn211113n!0Ga$!+#7-3nQ1{Q!$m|$WO2SZ2p+01LO6i3o4Hhi0pB013oi3p4Hlo!s4%p!0IRBi3q3Hb!sS%q!sSEr6Hspli!#jG$r!sV'!0O#<213N!sb$3QV[!vi'{Q!4R&$IO2SZ3Q1PQG^QR@O!EWi'!/3i'!,=e2Q1!58N,!sB4X!s5,!sI,O2!s]2!,w01!s],M!s]+!&$h$Z4!0BN,!u0$Vb!'4<$SCO2O3i3s1q!v#$s!5=2':!tN+!sy$!%\n$!#w@'SSQFqO!#w8$!t$0f1!t#%C7O2SZ5!z\%3s!#6m&SZ!#7U&Gj!sc5Q1Pf1QVfO2Q!sa5g02a3SZ7!sW2QGoQGnO2!tE%HoO2SZ8!sb'!#y;%G!$xD-!uE$O!v@+!,,L$Z9O2SZ:O2Q!s'$!',;1Z9!,@$$Z;O!',;/Gn!}4'!#Zh/!sy&<!#Zh2!7n}5:p!$|+'Z!#b02Z>!#Zz5!7n}6Z!4$<0G!41G2Z@!tm&GmO2SZ!3$W,V!3Dh+N!3Oy2Z!9CO0H!4~?4Z!-9}0N!&$81SZD!#b0/!&+D$ZE!#b02R!v5-G!+e-2Z!3SO0!sX%!@`W5SZ!3%K0N!$af2Z!8nE3!$~8+!$|&$Z!}|$J!#av5!+Ca+!&&r$ZK!x63!sP'!2VL+!%aW$ZLO2SZ!;pF2Z!4$Q3!sd%!2Uq+!&':$Z!$mx4Z!4$X6ZOO2SZ!4$X2ZR!#@;;I1QI2QI3QI5QI6QI7QI9QI;QI<QI=QI?QIAQIBQICQIDQIFQIGQIHQIJQILQIMQINQIPQI!'JJ$!'4EfA!'4+k27f0O2SZS!'4-9!w-$!3s=0!'4-~!'4-Qp!#Kg/!uP$Z;QFoO3QT}Q!'3y5J!{/+!~|'O2!7`I$HtO3QU1Q17!'2c&!'29$J!{7+:!}K+!'23/!%-`$ZTO2SZUO2SZVQZV!sj'4!%1j+!~,&WO2Q!'3\IJ!|0+!}6'!tI2!%/?$ZXO2O!7MO$dQ!'3G$!'333ZUQZW!'33$!sO$!'3,AZ:!,?V$ZYQ!'2{$Z9QC4QZ<QZ>QZ?QZ@QZAQZBQZCQZDQZEQZFQZGQZHQZJQZNQZPQ!|]~!|]11!&fvA!s+%~!3#<2!$he-!s2'!#J2B!'W9D!2{^,!'2V$!#J2L!uE,<OQDs!#6S'!$PO$!#`P3!#`D1!}c+!3}O9fIfp!;t^~!;t^T!}q-!yo~!yoX!@qZ6!#5V+!s2,p!&L0$!uH$!vt~!vt5SZZ!s/$!#UHB!@:>+ZYQFq!#M:'!'K_/Jp!+Mp/!,];&Z[!#DM%!9r$$!#6E&!4nt1!,Jp%!%@v&O2SZ]f0!$>X$!#_x&=QZ]!t>3!+[Y+!1Sz&Z^O2Q!s'$C7O!'Kf+5Dg02aMSZ_g02amSZ`!}+%!s-&O2SZaO1SZbQ5FQ!s1%cQ8A!uj$]!s/'^!s/&C7Q5D!s^%!'l5'17O1g02bWSZdg02cFSZef0f1g02d5SZf!+6<$d_SZg!s1%eISZ!&v?$?O2SZiQ!s?$Q!s:%!@[P+Zj!s9'!<&B'ZkO3SZlO3QZlO3SZm!sa'f!s+$!s2%iQZjO3!s'$SZnQ!sZ%og02f3SZpQ!A`J+2fO!tT$U!zc,!4zi$=g02g@SZqQ1Tg02g]SZrf1O:SZs!vC$_QZ_!uA%h!$Dq$hf!vj&O1SZtg02iNSZu!t'$Tg02j4SZv!t9:Q!t4$QZrQZef0QZmO<Q!sSLoO<O4i3t3lm!0y\$t!Abe$O7i3u7fv_list!s?$ui3v8hyp!s8,v!zQ0GlQZ\O2!s'%!z5+GlQZ[O2!s'%HoO2O3eQGn!0z|$w3Hpw!sq$wO4QSSp+01cO6QVbp+01A!#;p%!7&n$!#P9'N!zu+!#Q1$!#N[$SVQZ6Q!#N&4!|:%H!6]p%!41s%Zw!tY$!s'%!#N:,SXQZbQ!z{,w!s/&Ho!zr/!zp'QZd!vc$f1QZn!y]1ig02j!/ty$!#ia&!yf+xQ!yY-QZsQZtQ!xX'!w~MnO<SZy!sVMxO<SZzO4!xR1!xG%!x;6SWQSCO2!s'%2=QSX!#T#%eO!#TH3Ie!vb-O2eQVbf3f0O!;wj&!7/`0!0z47!#SZ1{Q!5$m$J!#S'&RD!#4=&!Cp5$!sV4!%RZ$KO2SZ{!#U~%@!sY,!#7#&{!%Rr6!+KH$!BKe%!sO%G!uH%Q!%Ad$!41D'!yS&|f1!$O>'2FQ!1bY'!#6z%}f2QWHQZ}QW@f2O1QC9p+01B!$OK-f2QC9O!s'&1!$OJ,!1l''!1e8$Z~QD6!$OJ/!1Ay-!4c6/i!#P{/O2S[0!#Qm2!&2{-!4Z\/000S[1!#Qm5!?P,6[!@6^7!sU'O2S[!4]`2[4!tm&ZOO2S[5!#Qf5!;Xx'!%Mm%[6!#Qf:!3#2+!%HX$[7O2S[!%5>2[9!#Qf8!3##+!$<X$[!<al3S[!4zL6[:O2S[!4zE2[=!#A>;K9QK;QK<QK>QKAQKEQKGQK!<ND&I>O2S[!-kS,N!2Ad+V!A%k1S[?!uB4lp!%?</!$82$[!7Pm3S[A!uB7@O2S[!4'D2[!9Gz0!$9W$[!9Gz3!3Xn5!s>$!%Ac$[!/H=2[!#X[1!sR$!3Xn6[!3[$6!sU+O2S[!3[/2[!vk+IO2S[!#XT,O5!yS;!#SM1S[KO2S[!0$-2[M!yS9!1X02[!4{b4[!4{b6[NO2S[!,|P2[!4{b&I!{|$!4{[,O!5TV>!$:Z$[SO2S[!3ZZ2[!3ZZ7!s]$!%C%$[!3ZZ4[!3ZZ6[VO2S[!3ZZ2[Y!#rJ:!#rbJ!s%/!%;$7X!tt$Z!%:p+!&7b'!2H+0!sc2T1QV=!&7GD!3}A3V?!&6k8!s1$Mw!3PZ2O!&6u~!&6uL!4]27!%:CD!+-C+[[O!&6bb!80m+!#8C%\Q8VQX:!$]BJ!$^6D[\!srg!-Vg$!,AAK!&8OD!4$Es!&7z~!&7z3!v,%!,7z+[]!%1RB!%8Y<Jp!&7}K!+pMD!&4gD!&2P,!%0A-O!%0<}!&0n~!&0n}4O2O2Q!>SQ0!#r`%9Q2=!/pe$O3Q1IQXB!,9d&:!80I,:O2S[^!$`j$<O2S[!8z/&!2Bn6=f9O2S[`O!$_s,!FC7$Xf9f=O2S[a!,9[&QDS!$a3&?!FEJ$6QT!sv$!:tx+DR!:tiFX!+3j/PQ16QXI!:tX&QX{!$c8$?!s2&XQ2=!,:-$!#HN%?f>O2!+P,$!vD/!#<6&b!s;5!s+P!&15~!&15bJ!4d?&!1Vr+!#M\$G!s;&!&%A+iO1QJ!4d??i!s],O2S[cO1S[!%v8%[d!#?a-!s$%S[!9S$'Fp!1Tp/kO1O3S[f!t[5WO3S[!$}Y'!u0'!$Bg$[!$}R'E!su8i!t<5!s]$j!$BJ1!s`22S[!9{%%!3@^&!&1G,i!&1G-!s^$!vl,S[!9{%=3jO3S[m!sS%2S[nQ!%h-1kO1O1S[o!vr1pQ[XO2S[qO2!wS$S[!4\j2iO1Q[lQ[r!$B`1[q!sa$Q[!6fx%[!+mF&!t$&!DD`%!&/W$!u@$PQJ^!#ZZ%[p!$BE3KZO2S[t!x9'u!xD,!#V;&2PQ[c!v103S[w!sC'N!sC&E!sC-!$B`/3!z/&3S[y!zl3h!zl7h!zl/h!zlDh!s],O2S[zO1S[{O2S[|!zo${!zo7}!yY0h!yx3~!t^5WO3S\!3OR0h!z8'\1!zo0!su3\2!t<5!s]$3Q1{Q!yR%hO2S\!+%$&h!vn/!s:&!0ep'!3|I0fKQ[XQ2FQ!yw+!u}%\5f2fJfRfkp+01V!@;<$^p+!Bp-$3Fp!BeM&Sp!:tb%3C!:tS~!:tSRpB!%&u1!#Yl&O2QXu!#Y`%!%&s6f2QZ}QWHf2QW@QZ}O1S\6!#ZL6QZ}!2?V$\7!#ZP0f3!#Z=J[0Q[1Q[2Q[4Q[5Q[9Q[;Q!#V=U[>Q[?Q[AQ[CQ[DQ[FQ[GQ[IQ[JQ[MQ[OQ[QQ[RQ[UQ[WQ!#Nnp!#Nq4!#Nf'!8\Q'T!{'$8QV<!#Ni>!s[2R]O3S\9QV>O3!#O&U!s+%?Kf:Q?MO4f:QX5!#O78?O!;Pk2!#O7~!#O7MJo!#O74!&^Fe!#NR$IS!#M^f[\!%Qr/!sr`!$/l$[\!&`-'!s}L!#N]~!#N]9!-|;r!#N0Ec!#N0>i!#N0j!%]vS!;NC>!&]l=!v_<!,f;<<2!,f;'O!%]vt!&]OX!s@;`!&]iFa!vV>?!+`&2!#R<~!#R<-!%5=~!%5=%!#9up4jQ!&[{';O2S\:!#R@7XAO3Q1Xf:!#OR%4f3!54s+IQ1P!;E#$!sD&5f4!2@`$O2Q[^Q!#RI'!#RD/6fCQ!#R@0DQ16Q[a!/$N'!#R7-H!#R7-IQ!,dX&DRf!=cH,!t5&!;Gu/6fP!#R71Q!#R7%R!s9&!#QP~!#QP>!%3l~!%3l$f0Q[eQ[fQ[gQ[hQ[iQ[jQ[vQ[wQ[xQ[yQ[}Q[~Q\0Q\1Q\2Q\!4O~&KRO2S\;Q!#G:VQ\5Q[XfKfFfJfP!/&'$!#G$IW!}5$!#G$~!#G$[\6!#F|&!#F8&!%3Z0!#K&%Z|f1!10Y&f!+`C,Ix!#|0$D6!$1z+f1QZ}!$';$x3Hzq!t;$!#Nz&Ij!#|F+QO1!#{t-O3ei3y2H!$Sr$!0wT$s!0f9613a000i3z7HP1mul!$,8$!@fH&Z!'9Y,!6%j+!,FY$3QZ4f2!$+R$!sS%{QVa!$5~'Vb!uP+f0QIe!uH+0!sy,!-Z~+!&R?$\<f!@U>+\<QSVO!0{:+QHoQ1UO3O1S\=!#QG+2=QZ|!5}?$2=QIt!$Uf$\>O!&\c&Z}QN\O!0{C&\!42`&Z|QIt!sK+\!so$N\!w|%3S\!0,|%Q\!'lG&Z~QNDO!0{j+kK!si%QC7f0O4f1!$Zq/!v~%0!#rP$Q\=Q\?!s`%f0QHpQHqQHrQHsQHuQHwQHxQHyQHzQH|QH}QI!<0y&ZLO2S\!$SL,Z!8Dn+!#s7%6O2S\!5uf2\!%0z0[!C&V4\!%0s0[!6N@1S\E!%2hG!#~I$\F!$V~2!&I3%!$UE$!:CH2\!=MB1!sX$]!#z:5\!=MB0K!%6g2\I!$jf/!tg%HNO2S\!#z4,I!%6A+N!-=$2\!5#s0V!?]13S\!5#l0V!#wB2\M!#}U/!%8a$\N!#}U2!3{B-O1!tT3O!#}C5!>in6\!$TA0[!%5_2\!#zy&H]O2S\!#zy,I!:r@+O!2<=1S\!3~U0[!:E44\!3~N0[!0E+2\!%2:&HgO2S\!%2:,I!zo,O!$\d2\!%2:0[!:D44\!%2:0[!%3Z2\Y!#@`G!$LRDQO!&69=QQO4S\!8;BC!?H3D!2HoD!'S-OPH!#Ez_!%/nr;1!-]=+!#8E$4!&q:$!:md?!x;'!+0&h!#cB%]!#cBP!CW9'!#bn1j!#bn,\!$kP'!#bn1!8/]$\\!#AX%!sK&E!sK8]Q\!%,{-NQ[!'Q@+h!sI%!>Cp-P!sF&D!sF-_!#e:1!sc,2S\!?68'P!tP82S\a!#Bl%!s5&bQ!#k$-h!#k$-h!tH02S\c!#k$=!:aX$!#dQ$!7W2,!:aX'!sj'eO2!w5$S\f!#jj1hO1Q\cQ!s>'1!#jj&\e!~U$S\gQ\!7W&%\a!#jm%!s{$O!#jj,!u&$PQJ!F{W2!uh'1S\!#hY0\i!%-R;!50u,!vK&jO2S\k!#Jh+!y-%!>#2%!xg'!tV+J]O3S\m!$41-!#GL+!v<+[Tp+01Zfrp+03Ep+029!-qz~!-qzT!#F`,!#ep-Is!#BQ'!zH'!6@u$Q!#FM'\7!+ub,!#A&F\AQ\CQ\DQ!#?c=\FQ\GQ\HQ!#>:1\JQ\KQ\LQ\MQ\NQ\OQ\PQ\QQ\RQ\SQ\TQ\UQ\VQ\WQ\XQ\!#evl!$5c2!9C:'HO3Q;z!&IGB!#e'3:7f8Q:!#dv$!'D_I!$1HA!%ip-!#`SCm!#`u~!#`u7!5hdY!#`P9`!#`uF!#[[<p!,<_K!#`uu8c!#`uV!-HqV<2Q!@SH&!#`ut!#b<<!'?zY!#`uE_!vV>?`!u\I!&?7~!&?75!&Oc'X:!5u2&!&Ol$!+gJ1!#bk|!#b_~!#b_l5!vN$YQXyO3Q8rQT:!#`O%!0,931If:!9>32?Q16QVJ!0,?&Q?!AEW,:f8!<'Q$Q16Q!&>4$!&=W'Q?lfF!sq/!$5B0!'>q&VL!t;/L!t;$M!%oi&Q?jQ?oQ?!%LI&2!,A]%S\n!#d1%<f;!#<1/!:`Z%!-G~b!#bIS!#b=~f0Q\[Q!#GE'!#G%$\lQ\_Q\^Q\m!#I%2!2dXH!#I%+!2d/1!#I%,!#H~/g!#HY0QOXQ!2c];!sH&Z!#CA-!#Gt+!#CK+!#DT4Q\iQ[TQ2FQ!#E>'!$Rc$\ofJfLfrp+01]p!,|h%!#Cv%p+!=:p%Up+03BOR!~1$!#D,~!#D,X\>g02l1S\pQ!5iO+QC7O3O6O!%$h$!u1%q!s+'0123QZ!#c}&!#H[-N!#H[$q!vC&!0-K%P!vX$q!#aI-!$e^-!{G%!#E]%Fj!~},1!--{&M!/&0%!s7/!$^#/!/=H%!#Em'!,2M%!sU'LO1QFjO2S\rO2!,~N-!sd%!#c'%sQUG!s8,!#^N/!+:n2:p!+:n8:p!+:nF!sL$!+:nBZ!/S#1!t^&F!:R@/G!?Ew+V!'mt>H!:QT@N!%im1!6Gl/!tF%V!9ec/Z!;P#2ZK!ui@ZL!ubA!5`@1!#JE;!6H|i!#:D>!#\C2!#[gD5y!#[gd!#Bj9!/<x=!?zyo5X!,`89y!#\ww!#>c>}!0Du%:eQ!BL33QOI!&S}0I!?zF&\t!#;yQ!#;a;!%eC+!#Yc&!3C+2\u!#8r%!#:r'!#Y`'e!#Y`-e!#Y`'!$g6$\v!#Y`=!;Ae$3eO2S\w!#Y`+g!#Y`'!sj&xO2Q[HO2S\!7}h2eO1Q\vQ\!7}h2\xQHiO2S\zQ\w!#Y`%u!#Y`%!s{$O!#Y`,!u&$PQ[!7g;6g!#8'${!t_/!#Y]3JXO2S\|!wk,O2O2S\!,F:'!8RW%3e!uM1~!vJ0!'O~,!s@%E!s@-X!v9/:!tX-!#ZG,eO1Q[HO!/9@&d!sQ/!se/!s~'p+01Rfop+03B!7-n~!7-nRp!#=?,O!#vA+!#:w/\sO2Q\r!%T[+!#:%$P!u^&OO!/c[%]0O!%JY/2u!#;u'!%33-!$tg-!$v@$]!6OA-!s>$P!#;@4!s>$Q!#;@4S]!1o&1!sO$!6U'6]!6OP0G!;l[2]4!#\P/!%;\~!%;\5!%cr>!$<JD5V!%E8'!'oQ'!#6R@Q!#A<,f0QZSO2Q27O!%D|%f!,Q~&hO1!%?L%!%Dl~!%Dl^]0!u-$!%Dl6J!xy&!%D]$!sL$!%D]1!sI%SO1QZTO2S]5O2S]6Q]6!sI&27!%D&H!sn%TO1Q!%CaF]5!%I;$!%CaICv!%Ca$]7!%Ca%!}//!|j0]1Q]2Q]3Q!{2~!{2C!-C@3h!-C@0!%<r~!%<rB!s+$!%@hN!vo<!%=bR]!G6?%!#6A7!2d-&lp!+Z`/!%+A$]8O2S]9!#6Z0!sg&l!#5k'S]:!#6l'!6h}Gi!#G|&S]!1G0,ZL!#6v'Z!3Zg2]!1G00[!B9V4]!1G00\!%#Y2]!-ov<!3H|i!|r&!%T]`5VQUD!#6K$!3QB,!%T]Sf!,+&$!%qA$!vJ%!%TW0!x+$!$bg+iO!%TW~!%TWf]9!zb,!#6p=SO1QNEO!+zG&S!sS$!#6w7TO1QU!=A2%!%\G,!'\U%S]?O2S]@Q]@!s_&!sO+!#7<NU!t3/!%\n+!+bl%!#7RC?!tD,!#7YM!?%[&]!'{B$]A!#7a/PO1Q]8!}_H];Q]<Q]=Q!|K~!|K'!#7a3iO!3V82p+03A!#7a~!#7a_!vo~!voX!#4<D!#l~9!%W[+U>!#R|HS]!%~[$!;IN%Q1U!#4+$2!#GW/!#4-'S]C!#Cj'!$GR+!xO%2T!xO~!xO`!#<?-A!#;K/!+N`$3Q!:kL%!#;_&Q27!$#%/!%WD-!$90%!}U$!%:U,F!%<H+H!:Z_2]!24v0F!/PR4]!24v0F!/PR2]G!$$=~!$$=2!#N'&!xK'O2S]!Am&-!#hX&!#N'2!s>$k!#N'6!Am&1!sO$!'TP6]!Am&7!sU'O2S]!6oQ2]LQ!:\-~!:\-Lp!z/-i3{!+Xv$4!%{l${i3|!s7&!&Z2$|!yu<]DQ]EQ]FQ!xa~!xa7]HQ]IQ]JQ]L!-L^<!2NZ%!s2'p!,0x$!uv$!~S~!~SY!s+${!s+$|!:[Z$]:!:[Z$!:vq-R!~K%!3gXF!$qF~!$qF1!}70!$7u$]M!}73!5A9-]!0B?2]N!}$6!5A&5S]O!}$<!5@_$]!%E#2]Q!}$~!}$[p!x\-!x<~!x<Y]MQ]NQ]OQ]Q!|j8J!w4+!s2,p!,2y%B!|j~!|jnC!GMP%5fQNE!#tR/!%vF$!#tR1!&$h-F!@s+>!sU%!Cb>I!sR'!#@J15!$WQ5F{!tc/F!:#y+G!#s6>J}!tU@J!73q1!t:&[!,'D/[7!t:+[!Cc[F!5US,!&BR$]R!v&F]R!u{4!{L;!&C--!''U-!u3%N!?;>/V!CY6+[!,&~>J!A5KFJWO2S]!A#+9!ug$e!yR2!s;$f!yR-[!9}AD!??uBI!6Rn8O!D$$/[!&-V+[!<Gf>J_!unG_!wb5!tB%!A1@/[S!tB,!C]7>J!,6jFJdO2S]T!w29!#9E,!#9Z1l!#9Z-!<JW?!sU$!=dKI!sR'!u}4]BQ!#K#,!2I&+n!#K#$Y!#5f~!#5fk!vN'NFO2g01?J!#tY+TO1O1S]!&MZ&!3=V%XQ2FQ!s;1S]!,JM&YzQ]!#Vr%!#a</YzQI{O1S]!|S$X!s?$!so$I~!so&SO1!%3:-f0QDWQ!&T,'UO1g01BU!s\'!#v=&!,>6$]YQ]!6_B%]!,Iw%g01C<S]Z!}?,!&8'$][O2S]\O2S]]g01CY!#YJ&XQ17!+1H$3a!s4%!-=+$D>QTa!#Y6%`!sE&]YQ]Y!$/E%]YO2Q]XQ]\g01D\!#ZA'!s%-~!t%0!s19~!sS&!s{$g01EB!tP+EeQ1!9dj%O4!v>%!++M&Q21Q21QT}Q]WQ][g01FIS]^g01FnS]_!tR,YzQYz!tJ:]_!uA&Yz!+-W$!s>&I{Q][Q]^!u\$!sr'2G!sa/!sz$Q!w+$!x%'3ag01GM!w;,!s0-!2X3-!y<%<O<OBO<f0O4Q!wW$H:!wx,!3:$%!$?9$X!s>45!tJ+!s>/S]`!s5-!7T;,!s:'Q!2t/$!sd%`!$o[$2O2!sp0!5@D%7QJ8QJ:QJ;QJ<QJ=QJ?QJ@QJBQJDQJFQJGQJ!&?53!,@5+!'?8$]aO2S]!B6O1!sP$!,@5+!&N]$]!B6O6!sP$!8+m02S]dO2S]!&sf2]f!#=%8!,=E+!,-=$]!7[N4]!7[N6]gO2S]!&Aw2]j!#=2;LQQLSQLTQLVQLYQL\QL]QL_!v@&JYO2S]!8I{,J!1`/+\!2S>2]!@Vl0KZ!u%5!@Ve0[!&Fl2]!50S%f!C{^-fCO2S]o!w+/fDO!#A{=fE!#8qD!%%e$!#:I6!w;$!#Ua%p!#>X2!#Gi%!x^/!s>$!2]A$]!51x2]r!#>m5o!#M:6!<n10J!'}52]t!zq3!6D1+!tJ&uO2S]!+$L,Ki!tx2KkO2S]!+$L2]!+$L0K!,Qr3S]!+$L0K!55P2]z!tj,!%kl&!&|[%]{O2S]!0,f,K!+$^2K!u,$!&JX2]!0o%0K!0mY4^0!tc1!7vb2^1!#?a-!+,9%^!#?d2!+,9/!#>y,!58`%^!00y2^4!#?y44!+,K6^!#?|;!&nE%^!0/r2^7Q!&fR35!&fR05!#Nr$M!#@2/!#@+~!#@+Wi3}!#\w%2!s7$}i3~!s7&!u-$3~i40!s7&4pB2140i413z!Dh3$41i423H!s3&!sh%e!2Gn&]YQDW!1%W'!$H&$R!s?$VQVhO2g01>3S^8!#?R1!wK&]Y!&XT+Hp!#r6&!,ln/!HXr%!s%@8TO1O1O1S^!0@J$!s$+S^:O1S^;O1S^!+E|,S^=!#;V%LK!$6i/!5W,%!#;5%M!FB/,2NQM7O!&%;-!&w00!sC%D!sC1!$oh2!,WS%!$=$0!6%h2^>!#F~%!3PP'!$=$'T!$=$-T!t?02S^?!$=$%J2QVkO2QM6O2S^!4rJ2TO1Q^?Q^!4rJ/Vl!+R[$2UQ^>!$<=%!#SY%!sH$!wb,PQM6!$<=+!#EM'!uP&!$ne:V!uZ1!s$;!t_'U!t@&!&,&+!s5'Q!x5&+031!x-$!/sw0U!5Z/$!#@=,:!tM1!>_b/H!sB+!#9,,!&V%$^!A,|,!t\'W!t\1W!t\+S^Bf0QLN!s~0!5X7%!3?4&G8Q^=!#f6/!#5b%!w[$!,W~2!s;$!'@n-!tp&!s>$!#AF$^!Db??!sO$!,X8BK!2Mq1!%-#5!#:z'!,Vr+!+GL$^!>&{2!sM%!6'g+!%,;$^E!u92Y<O2S^F!u2>Y>!#P\EY!%j|0!#X8>!u?&!$B;,!u,,!s;$!#VY-KN!vt?!sU$!#VYBM!<x&8KR!tH/K!#U=+K!#U=>M!#[=@M!#Y>8K\!t:0!4fK+Kb!t:?Z!t:A[!t:8!#A#,!#Bx2o!vw/!7%c?Jp!'=K$!tOA!AVG8Kk!uc0!2OH+K!5{+>M!7&l@M!,e%8Ku!t:0v!t:,!ASb>M!ATv@M!:eu9!#A++!#AY25O!#AY8!'iL$^!=&p?l!&x:%!#ZQJ!'-k%^!;AZ2!#TI-!%4&8RF!$y-1RG!2Od/^If!@uEP!%^3?!E/D,1>Q!#>6$JO2S^K!$yNI!%51D!tO@!/:N$!:IM'!t<D!5FL,!$Wm9y!uhD!/3$'^<O2S^L!$qK&7S^M!$qDZ!xG01If0Q^JO2Q>1Q8pQ:gQ!'>1$1Xf4!#<z&!z%-!s+2!$WX7f!&\x%!'#k=fTp+01hp+01@fL!@r/~!@r/F!s+$!#t+B!#>3$!Ho6$!$7\$!<yn$!@^`K!5t@%!#EC';!#Dd'U!#EC4!9Ty+U!#EC;!3q^+!#EC,!#\7+!&5p$^N!#C$%!5sg'!#EC'U!#EC-U!t?02S^O!#EC&7QVmO2QM:O2S^P!#EC1UO1Q^OQ!s>'1!#EC$nQJ7!#EC%N!#EC%!#cs&1I!#CP,1PQM!:5/,J!'\S&!uP&!#EC1G4!#E,?X!#Cf+!#DD+O2!w;0!ub%!,+_&!#H]%Q!vp+V!wO4^!0;p+V!wO<V!wO7!#Ei1S^!55&&X!wO4V!wO/V!t?02S^!@b\&JzQJ{O2Q^AO2S^!9zM2VO1Q^SQ^!9zM/J|!+t:$2UQ^!4rz&V!wO3!3uX%^!54M6XO!1+]+V!w[95!wY:^Bf!5{/,Z!w[+X!w[4M!vh,Y!{p5?!v-+Y!wG<!&Nt$^!BLH2!6M72S^!BLH%!5y$+!wJ+Y!wJ/Y!tB02S^W!wJ&VyQVqO2QG7O2S^!/vT2YO1Q^WQ^!/vT/VsQV!:G|%^!=XO%!s|%!wJ/!3v]%G7!wJ6[!#RF$!5{|/!wM4UjO2S^Z!wP8!{g5!D2e%!%RW%^!>{}'!s7$3S^\!{j1!>|$'!sF%!wI8Z!{j7!8zm1S^!>{}%!#L}%!wF/Z!wF/!6Qt2^!&,,$=QK3QK5O2QG8O2S^_!wF2ZO1Q^^Q!s>'!wF%K7QK!,lz%^!>{S%!+zr&!wF,!3xW%G!=cX5!tz$1S^`!vR/!wF-Ul!w95S^a!tO'!#Pj&!%VJ+!s5'!#<L%f0!{p-!9MY+\!wP%b!wP0GB!v7+]!wP<]!wP7!-$B2^c!wP&_!wP4]!wP/]!t?02S^d!$m+=^O3S^e!sS%2S^f!$m/+_O!#3L&!sm&gO2QUoO2S^h!x32]O1Q^dQ^!A`=,!wY$^g!+z'$^!=4B%^c!x;&]!x;3!3{0%Uo!x;&W?!|=4HJO2S^iO!|;?!$lj&!4O'%!6'r%!v,'^!wF<^!wF7!-+82^!@]g%!,ri&!wF-^!wF/!6Y61S^!@]g=3_O3S^!s|$^O2S^!=46+!#Td$!u<,S^nO2QGAO2S^!=461!t@$^kQ^!=462^n!'sq$^!=4-%^!0>n&^!wF3!3}D%G!#9G&WF!wF-HL!w98!|8-_!|81_!|86!wa'!}J'!vr&p!vK+`!|L%qQV7!wj8!,Cq$VY!tJ3c!tJ1c!tJ0!sk3!&];$^rQ\!CNb2!&[03^!>3G&h!x]4f!x]/!'ZL'!&]h%^!>3G>!=vU$3fO2S^!>3G,h!xZ+!sj&vO2QI!y$$!32o2fO1Q^tQ^!=4?2^vQIQO2Q^!=4?%^!/Lo&f!xZ3!u#$PQI^!#ai,a!tM/!xi-JZ!xe?g!wA1g!wA/!%U81!&?X%!v8%[!:$P,k!uq+!$Ke$^x!&@D&^!$yv2!sj&^!$yv2^x!&@D,[sO2Q!&?P&!tQ0j!w|/j!w|+!$Bs$^z!w|>!:dF$3jO2S^!&m$,l!u1+!sj&|!#4['!sG+O2S^}O2S^!:`e1!tO$^zQ^!:`e2^|Q]TO2Q^{!x6%!z^+!7_c1!xL&j!xL3!:`{%^}!#;]5l!#DI,j!xX2!#sm%\O2S_0!xa=k!xa1k!xa/!w0+l!w0/!3;w+!v,%_1!w0>!FRd$3lO2S_!8uL,n!u,+!sj&3O2Q]qO2S_4O3S_5!vy0m!tM/m!tM+!#z2$!#Hg%!5_:,!:[t'!$GM%_6O2!7T21!vh$_6QJiO2QJx!w`2!7:]1!w`&m!w`3!sM$PQJ!1Nb,Jy!tH/!wT-M[!wI1!uR+n!uR/n!uR+n!uR-!vv7o!vv%nO2S_7!'f3+0!uq+!#{c$_8O2QKg!uq5!Iso&]{O2S_9O2Q_7!u|2!7=12_:!v#&n!v#3!:Ws%Kg!za5!sb$!tb0!v3/_!zT;o!zT1o!zT0!'hE&0!vY-!up%D!t|-;!v\=41!'ii$0O2S_<!v\,2!tx'!sj'=O2QMeO2S_>O3S_?!vb0!s]+3!s]+!,:l$_@QKwO!9f:74!8|,$4!sM$A!w71!67<3_B!'jM%1!w72!sP%PQYT!w763O1O1S_C!ta/!w:-L!#BO'S_D!uF0LAQK{O2QLD!tf2!68>2_E!tf&!/WS%S_F!ti,!sS$PQL!#I<5!se$!vI'2!tf3!%d=%S_G!x{2!$$:,!s5'!#>O0!wT16!t1+!t|&HQMu!wT:!:LK$44O2S_I!ul2!6f<2_!-kg%!s}%O2S_KQYwfZ!Iob$!#AJ$!ub-8!wM%!?T>%!#gs&!v-$!s;+6!uz1S_MO3Q^8Q!+[\0!v&&XYO!$8n'!#g?$F!t6&!&P/$_!Ar7-Ep!6^R2O3S_!1`7,!|9%!sc,!A=w,!tI%8!&Q~&_!/:H$:!sx5!#9J0!tb3!tG/!9dG$X!s;,!sv,!~Z,!#<V+!6g&%_S!tu,!t30!to,!'y`&8O1Q_S!&UO=48!s],O2S_TO1S_U!v{%_U!uK5S_VO!#4F4!+aU&X!s5,!#{r+2I!u~39O!,fz,!w_-!+@e+;!#Yb0!ue%!s]6G!s>'!43X/!so2!wV<:!tV:!-oe'4<!tV7:!tV::!tV4!so1!#7z84;!vZ1;!vZ+S_Wf!40+/4<!zV+X!u&3!-lp'4?!yr%Y!u,3!;+i&S_Z!u03!;,r&S_[!u3,!sx1!va5!tE$!-m$'4@!vI7>!vI:>!vI4!so1!vG8?!vG1?!vG-\f!4]5/4!:,#'4B!te7A!te:A!te4!-kN'4C!te0!ss-B!ss:B!ss4!9~m'4!-lC%!uX3C!uX1C!uX-]f!&^v/4D!tD:E!tD4E!tD+G!tD-!sY-F!sY4!4'$'4!38L/!tu'G!tu1G!#Rd4!t#%H!t#4!/>J'4!%W7$!$%U,4!,gL$!$%U0!sM&!#yc/!s>$!-G&2!$%d74!Bg=M4M!sx2!#{R,E!t@+!$/L14!-jg94!-jgG4O!tmI!sR'!tm;!+h@,!'h<$_^!$/E1!sF+!'<V$__!u'3!sI-!1vG'!u3=!sT-!%6x$_!BinF_`!u7=!tI+!y4&!$U%$_a!$1]64!%8F'4!']5$_!-m2:4!-JS'4T!uLG!s[%!'g1'4!#st$_c!uSGcO!$21U!t0%!{Z3V!{Z:W!{ZHX!{ZNX!ykH!#s&$_d!yk;!#nF$_e!yk>Z!ykP!#ow$_f!w>Gf!yk>lp+04!$Sg'4!#lV$_!E;374!#hS'4!#g+$_!E;3:4!#d]'4^!ykH!s[$!$9x'4!#iZ$_!;fWF_i!uS;!tM,!$4e14_!yS5!s>$`!ySC!sL$!A+gI!sR'!~/C!vI,!#d4$_j!~/8!v;,!$WB$_!7ic:4!$=8'4bO!~/L!+U2'4!$=m$_!;gXF_l!|$A!tS,S_m!|$6!t>/n!|$9!sI$d!|$K!sT$!%ZB$_!BtoF_o!u7;l!tF+!$7A2!'EY5!s>$f!ySC!sL$g!$7>Mg!yS5!%b^+!$782!AkqE!5eQC!Al;,!@_IRQ!@^`1H!vI1!s5'!#A:%!z3&!%]u'!v5$|fK!'hn~!'hn^p!$2g,!$2S$pB!70W~!70Wo!#PA7X!s8,!wS&!,4+'1!#SV0!/=}$_p!#Po+O!#GD39!#SV-9O1Q_!?#9>49!s],O2O1S_qO!#SS$q!tB/O!#QJ@!sO$<!uG4!:im'4:!uG:!/Du$_r!#Q`+!uG5:!uG/:O1Q_!HL|>4:!s],!uG%!'/B%_s!tB/!uE+!#Qj8!sO$!:[c$_t!uJ0?!uJ+=!uJ:!#[J%u!#Q}+!uJ5=!uJ/=O1Q_!DGU>4=!s],O2S_vO1S_wO2S_x!uP$w!tH/!s$%S_y!tD&!u/'!:^X'4>!u/:!:]<$_z!#Rj+!u/5>!u//>O1Q_z!u/?>!s],O2S_{O1S_!@cf%_|!tE/!u+'}Q!#Rz$!u+'!E0+'4@!u+:!/=P$_~!#S1+!u+5A!u+/AO1Q_!H6<>4A!s],!yY$`0!u%%`0!tB/!{v-!t`1!4Wp$`1!#Sv+!t`5B!t`/BO1Q`1!t`?B!s],!t`%!#gm%`2!tB/!{7%]!#d}%!t`-!3La$`3!#T:+!t`5E!t`/EO!$ZF/!#SH$S`4!tr?E!so,!tr%5!tr&5!sk/!tr$!&In+!#e@,HO1O1S`6!#U<+O!#u^/!6&7$!#Tp'1!:Qm/4!-=$$`!0K/2!#=T$!#Tu+!1/j%S`!,$P%pB012if@Q2FQ!tI+!4ER$`9f?!-+5$!tC%F!tC5!#Vl$2=Q`9!tA3!/x='!sK%!yE+!'ml-!ut/!3fS,!w4':!sM&!t$2!+Ag'!#W$$O2S`;!'nSBxQZn!'n'?zQZy!'m%E!#lz4I!u--!y}&<!w|-`8O!&wE%Q`<!s4%`8O2S`=O3S`>eQ`>!'{L,PQ`:!#jf,`?Q`!+?\&If!DS%$!wD-!#Yb%!v<1!+DF'!sE%O2S`@!xW,g02lZS`AQ`?!sq0!0m<$`BQ`;!#RN/!2^x$`!D=r24!/Gv-!sn&:!wX-!#EO-S`!D=r54!2_/6`!D=r;!uB'!#EU-S`F!#[6/!u9&G!#[92!#]$5!#[f+!ty3!9@I1!#[z&!ty5!+tv6!#\Q,!ty3J!#TU5!wf+K!#TU8!to&!u10_!CEf3S`!4'X0_!-%L4`!8Ag6_!%803S`N!#Ov2M!yc+!-~f%S`O!#Ov5!/I3'4Q!u&7!8d{3S`!4TU0_!8kf4`!A8w6_b!u&5R!#ZVG!#\g$`S!{-3T!{-:U!y37T!{-6!9OV6`U!{-<V!y37V!y36!sO&S`W!y39W!w/7d!u&5X!w/1!7eY3S`Y!w/7!7e\3S`Z!#ZG2!$Gw'!#[t&S`!8EA54!%0%'4[!u&7g!u&5!+xl0_!-+M4`!+xl6_!A5{4`^!#Yv/!#\>$`_!#Yy2!$oa5!s>$^!xs7`!xs1!sO$!,1`6`!8FU6!sU+!ty5b!}23!#^F+!tV&S`c!}26!#^F+_!v}7j!u85!DBf0_!7:S4`!EtW6_k!u&5f!#YY5!#]N%S`g!#YY8a!tt7m!tt5!=Fr0_!,$44`!A;p6_n!tt5j!#Y>/!#[I$`k!#YA2!-;}5!#Yn+!tk3!BdD1!#Z&&!tr5m!xs7!#ZY+!ty3nQ1!$i_C!s+&!$i@$!8D@34Q;|!/&%%QQ!$i\D!$hUg!786K!#[<-y!$gWe!&uv$7HQ!&?jN!$g8'!-aW'4!-@7'!#[L$~Q!#5=-e!sC/!wy$!,BJ&nfz!7e+~!7e+T!$gT9`CQ`DQ`EQ`FQ`GQ`HQ`IQ`JQ`KQ`LQ`MQ`NQ`OQ`PQ`QQ!#<?=`SQ`TQ`UQ`VQ`WQ`XQ`YQ`ZQ`[Q`\Q`]Q`^Q`_Q``Q`aQ`bQ`cQ`dQ`eQ`fQ`gQ`hQ`iQ`jQ`kQ`lQ`mQ!{V2!{YZ5!2wu%f1Q!,1$F!4fDg!{YL!ADg-!s}?A!?}50S`o!&b}^!vu3=vQ8p!1p-$Q!>mk$!|>M!s+$m!|DK!|7,!#M</e!#M<,bO!2jD%A!|S'!$q%~!$q%iO5!#O+&:!#NR$`;O2S`p!4}6-IQ`=!sI$7Q!#Se$!#O@+`B!#O0,!sp&!v>/K!v>-!#S[$`@!s'&!%R}/!#98-!#L_%qfi!#TT$`pQ`q!%cf$!#KP$I!%W9$6!#Lm7!1^K&!~o/!#Cg1!#IM+!$%U%!#Cd5!#~A+O!#=o5!sM+!#~A+!#Jg%!z@1!#<=0!s['!#~L+!%Vo$`!/apF`!7}i;!tM,!#D/2QO!#D/8R!#>:4!#D+5!F^EM!#KN$!tm9l!t@+!#@%2!6xA5!s>$T!tmC!sL$U!#rDM!$%w$`!/eN2!#3T1!s%%!'cS2k!-H-0bO2S`t!/D%&!1?T&;x!3d1%!'dC;!6[h2_O!1AS&;y!s@1[Q!HgU$S`u!+5%%S`v!'dfF!s+%8Pf2!9jy$!,CE'Nf3Q:!2LqexQ!@3i-!#9e_!-CK-?dQM}O3S`w!s-$Q!2K_n78Q!7Lwh!1:W$!%/-K!sr@T4!srP[!<cmc!6iM-`w!4Z/hOBQ8V!1|V-!v{d!1E=4!%0O+O!&zwmQ!~V8;2!#:a'!2Ag$f6O2S`xf!%s;'!+/e%f4!%1C$1If:!s0&X!3^^'If6Q1Pf7Q\!CQh%!#3l$P!3]N$f7O3QRgQ16Q!2C1$9!%1uD!s+A!&whIf0Q`s!#:[2!%-E'!#[]&!#=Q/U!#=Q,!%P<%!#<U,!#7b%D!s2&!#8[/!%,0%H!#9;&9f:fqfrfsp+02Ff<p+041f!92+[i433Hp!xp$43i445Hprod!s5$4!s+,3!#~W%!s+$!7FP~!7FPMi453Hz0!ts$5i462Hs!s2$!%4Y$Ri473_H5pB0147!$%,Bi483_H4!sS$8!,1`1!sS693_H3!sS$9!sSCp!$&U/!v&?!$&U~!$&U4!s+$3!wDI0!wD6Q1!&cj&TO1QNiO2S`yp+032O!/&o,`!&>K%`y!$/n&!#eF,3!$@v63!$@v-V!Fg6?!sU$!$@gBJ!Fz~9Ep!%8p'!#ly0!%1e&!#G22!%0#%`!Cu4>!sO%!BCqBJ!GQW8U!$?i/J!-s+,!Fo0>H!=$r@J!=dY8!#aO&!%-n,!%#{&!tP+]!-lY2]!05Z@]!%}U@]!056V!$>_$`{!y;3!,m9-J!,/b2`|!y>6!,m96`!:;y0L!2vU2`!&|K&JQO2Sa!+`n,J!,hn+I!=k-1Sa!+`g0L!%n^4a!+``0L!4L+2a!4Ma&JX!y%0!4Iw+!9YW/!wO3\!8P-@\!8O{=!$y|$!#Lh1!&F`/J^!{f?!sU$l!{fB^!>NT8J`!uc0!z<,J!=o0>]u!#K~E]uO2Sa!/oD8Je!tE0!-sc+J!/pX>]{!tE@_!#3|9lp!$qe'!#N}10O!#N}8!$o4%!w9=!sL$2!#N}M!%nc$a!?]+1!'={=!s%8!#C}81!#O^9!-p]/!s%1X2O1Sa6O1Sa7O1Sa8O1Sa9O1Sa:O1Sa;O1Sa<O2Sa=!sr0a;O2Sa>!+5p2\9!CL,,JO3Sa?!#PW/Sa@!tj9a9O2SaAQV<!sP+B!sP&!s/+!sY3:O2SaC!#R92`t!#Qt'!so&D!so'D!sx3!s/,!te4!uf37O2SaEQ!uF%!t#&F!sd'F!sd4CQ!1m5+aG!tF=G!si3!s/J!#S?,!s$G!#f&8{!-uCC?K!2XN/!4U4&:4!-uK%O4!@c}1!#ft06Q?L!@ci0!@cupg!G4o$Q3Q17QD<g01QV!>U^$3Sa!4Ubb!@c=H4Q!@az%aI!#VO/!tFE!71}E!tN?!+<<$Jo!1p8'!#QtK!4</E!s=9!#ry-!'S]9!728A<1Q!@fWR!1syD!1ruD!5jWW!xN'B!#]W$aJQ8V!2~W+!-FLD!4>uE!tN?aIQ8VQaJ!xCJ!-uGQ!=qwr!uA@!+e\$!#pF'!'W>B!'Yx<RIQ!E-BJ!4AVu:B!u&=!1x$<!'Z]VR!@ihX!#^U$?X!1|'+!7T#'?!=0@'O!+?Ht!'\6;!1xL<!@e6=!#3FA!=||/!1xvD?!1xv>?!1xvk!2\W[TMQOQO7Sa!4eWC!1xL-!vY:!GwVNw!1xH+7SaL!#bz4!s$7!+Bt~!+Bt~!+Btm1If2!JnO&f!#c~$!+BK+VI!0Q]$I!1x+$4!+Bg$QVKQ1Xf6!1yg%fA!-t%$!0@V,!#JF$!1x\$Xf8!s/%!sk$<f9!-N;$!sO'5Q17fAf>!-R&-X!>eL%fBf!I;d'!@cx1fJQ1IfB!1zx0!-PS$!t\%BO2fLO!$UE/!$Kj$fCO2SaMQ1IfC!-QK&aN!'aG+Af>O2SaOfO!s`&Xf>fAO2SaPQ!-Q9-!sy/BO2Sa!7w<+fBf>O2f@O2!+D$&!tW'!u@$!4c<+fCf?O3Q!-vh'!s:$D!%$^&fBf?!uU1!@@6%f?!uU$!;u,%QaN!u-%C!ua4!8^m$f!K'@&!sP$6Q!us+!FKM0!s+~!s+4!#j9I!s+$!+FF~!+FF6!va%M!-5A&!#SQ%!$Yo00!$Yo-0O1QM!-5A?0!s],O2SaRO1Sa!5C3%a!5C3%4!6E--!$cb-!2Z|'!sH$!/zp/!sB%!/zp,F!s;1!-3%,0O1Q_;Q_>O3Sa!z?$!%G81_=Q]}O2Q_<!%B&1!tN1!%Mg%!u@%!~4&H!sM+PQM!-1|62!#nm,!vm&!$Vk'Wn!{I,Sa!&RP+2PQa!5D+'!s\$!'OM,a!5Df'!s@0!tX,Me!wS+!x7'!%K^&!x703o!x7-!s3$!x7@3o!s],O2O1Sa!>$Q%aV!x4A!9d0,!x40!tR,!0$;2o!xI2E!sl>F!sW1!#ZB$!w4/!s8,!u|'K!ui-1L!xL-!t`+!#co$o!x#/!y$/:!s0+!#[M&!w0$!tk'p+01WfOfefgfk!'ih$\!'im&3Yfvfzp!J~X&ep!32H%3Mp+02Ap!2/M&!sR$!w=$JO!$5}$!&$p~!&$pe!#6z/!@i[$f{!#6e%g02mHf|!&ZGG]bQ]fQ]hQ!&WiU]kQ]lQ]mQ!&VU&!#eL/!#ea1!&{2-^}!#eaCm!$3<L!%Z]%aW!#dT8!%63/J!%5r+a!#n[>K!%-NFKiO2Sa!9BO9!1$h/J!%0L+_!#rx>K!G~xFKsO2SaY!#e~<!}A&!#e~1!-SM-a5!#eoC3!#eoM!%W-$aZ!#eoH!#D?,!$FP4!4#dDaL!#V=d!2^2P!#JQ9!&7yM1>Q^9O1Sa[!#JY,!#J8_!1PF}!#3K$Sa\!+GD,!&8v+a[!#CPA!#BN<!+G@VY!I7;%!z}'!#AR01!#AR-1O1QY!I7;>4!%_f0a]O1Sa!0+p%a!1Fh%!{2%!#AR5!%_\03!tU5!#<D1!sW%!#<D1!sl;F!sW16!#?e,]!#;R'1!%Ny02P!sC&D!sC1!%uQ1!vW-IQ_B!}h/!#C</1!%dT-1!s~02Sa!B$_&_AQ_@O2!w-$Sa!=#31!s]$a_Q!s>$_!3OT,O!&TT/!wo'3!#=p-:!v<4p+01XfKf{p+03Np+02B!+E?~!+E?^pB!&y30!x'&g02nbSaag030=Sabf|O1Qab!#:T%XO1O1g031TSac!$,k+VO1QH~O2SadO1O3!KD4$e!y#,1Of|!sh,Qad!sJ'SaeeQaeg032l!su,WO1Q[3O2Saf!'zB/!$+{-Y!#8}1!$+:&!#8}'J!A]h?!sU$!</jI!sR'O2Sa!HGn2!'{}-!tm%]c!$']/!6VC+]!#{$>^!>jmF^DO2Sa!HG^3!$'`E!$dP$ai!$'`2!$dP-L!>qj1Sa!5X[1!sX$!$dA6a!5X[7!sU'O2Sa!/p-2am!tm&IbO2Sa!F%c,L!-l7+L!:3X2a!/s'0K!&WA3Sa!/s'0\!@XR2a!/s'&J[!wl/\!198+[!E-Z>K\!$#n@0!#@n8!#Dz,!#E71!'-g-a!9_A?!sU$!'-gB]!&Tw8J!0w]/]!0ne+a!&[@>K!G`T@]!>;J8Jh!t:0!<>~+aY!t:?!$,-@]!?Up9!#DR,!#Dg12!vw/!:dn?!sU$!>>/B^!,k{1!#@,H!$d&@OMf2Q8Q!1qa'Sar!#{eC!#jbU!4XO%!4]'&!$LGA@Q78Q!&Tv-as!#ELBY!#q1qL|!4]|?Lz!5Q;&at!#rRq!4^#r!1r1D!,5|<Lz!5Q;+a!C,1+as!#kbe!-qRy!|8$!4]^$XQOC!$Dr&!-qb-!#82%!,n@%L5!$OiD!#d8B!#HnPL;QL<QL=QL>QL?QL@!#F6/L9!#EW'2!#F63!sC%D!sC1!#F622!#F6-E!#3c+!#F612!#F6-2!s~02Sa!+4G&LDQLAO2QL8O2SawO3Sa!AH'/!s`$avQa!&;e%_FQ_!4X'1!#FA/2!:2u$3!#F7-:!tP+J!ty&!$RI/!t`&y!to,fMf|p+03Op+02C!-_8~!-_8^p!#F[7PQaaQabf}!#FQ-YO1O1QacQa!7:k&af!#F;,PQ1Of}!sR,!sD$!s,&SazeQaz!%CA%!&6b'!0K:+!&]y$a{!wJ$YQ!;,L-!&S6'!$L/%!%=w'a|QVr!$m9$!'?T$2i!+$</!#G'-ZO!#G'5!+~T-a!&o[?!sU$]!#G'M!%e,$a!#<|2!+%w-!#G'%!%h7/]!14_+a!1V/>^!'6bEQ^EO2Sa!'Qi3!#G'E!%`X$b0!#G'2!+~t-a!1;Q1Sb!-+#1!sX$!+~t6b!$JE0K!'fp2b!$JE&LZO2Sb!5py,K!@C6+\!6IF2b5!#A^0!+}T4b!5pk0K!+}T2b!+%5&\!%f7/K!#H6+_!Cg1>K]!wZ@K!'Q=2]pQ]rQ]sQ]tQ]vQ]xQ]yQ]zQ]|Q]~Q^0Q^1Q^2Q^4Q^5Q^7!#B#f!%#'+!#B+&!#B>&!9BaO!$h9D!-ov,!#`v:!#?yC!#=b,!@nd\!,Qk'O6!#>M~!#>M\!&qc$!#>5%IQJtQI\O2!,$2`!4t7\Ll!#:^%!#\0'!#^G-3!#_v-3O1QLl!#_v&!91a1!2#e'O!#_M0!2&5'!sH$3QN7Q!90x;!sH&!&pz0N4!#?$'3!#?_3!sC%D!sC1!#?_2!uP,!//I,!tD12Sb8!#?x%5!#?x33!#?x-3!t?02Sb9!&D^=!I`2$43O2Sb:!&?Q+5!#;K&!sj';O2!vx$Sb<!#_h13O1Qb9Q!s>'1!#|a&b;QMqO2Qb:!#|a$b8!#|K%!#cu%!sP$H!u#+PQLl!#|K55O1O1Sb=!t\/!#|N,!#:}%=!v8,!vQ1>O2Sb!$,=,Sb@!#B=9!yQ&3!#B3-:p!wM3QMqQ2FQ!t^+2O!%/`%ef}p+0!F56$D!#B6~!#B6j!#@`2!&T$'Z!&LE,W!w52VtO2Qa{O2O1eQZ2!8@Z$!:yD,!#Ar/QZ2O3O1SbAeQbAQ:!Bm,$!;RD&[p+03YO2SbB!#B%+Q!KH8$!9k,,!#b5+YO!7v\4!&oQ&SbCO3O3!Bm|1!'TH$!sc'f0Q1{Q!:vz$!tF$D!<S+7YO1Q`zO2SbE!y0%3!&rw%!$5X%!#?&%!'j>2bF!yd/!sE$G8O!|e$!&Il$X!tb/!si'O2Sb!:G_,!BmI+!#FV$SbI!u`0!#3`0bI!uU/!sC%!&tS>!tw&!26d&!s5&K!#3O-!sT$!Bm2+!tq'!/|;$=QbD!#GM+!/$k+!sK&M!&pG&b!92`2YO1QbLQbN!#3$2MQK6O2SbOQbDO2SbPQ2UQbJ!&tuB!&N?,!&pF'!&tf2!&pF$SbQO2SbRO2SbSO2!s$5pB0!3#K+bC!x/$!yW1f0!zr,\p!{J$2SbT!tE,!zr&A!v6/!yc'Z!zr7!%Sb&bUO3SbVO3SbWQ!zL3f0!zD$!zA3!yc%!yJ1Q1NQ!t_0bV!v3-4SbXO1SbY!y^=!sF$Z!8;3&!yY%!y-8QbWf0O2Sb[Q!xS9!s>&!w2E!~D&!w44QbUQ!v+&Sb!&xv,1PQbUQ!BmG+!v0?bY!8=N0bZQ!w1%]Q1!BmC7!{q'^!|$/!uu%!BmC$bWQbUO2Sb_!un-f0Q!s6-1IQ!z}&^!z}2bR!v'7!z921P!{J/Q!#=8,1@O2Sb`O2Sb!-Y&$6Q!v751~Q2!sS$AO2SbbO2!BhY,!#4H&f0!#4@%!vN5!s`%!u>$b!?&E'!tP,!s{$!0-/&1P!{T2O2Sbd!#3Z0e!v[%!sO%!vS0!s94!vV,d!vV/SbfO2Sbg!#~]$bQ!va9!}v3E!}v<!}gAf0O3SbhO3Sbi!}@7bbO2!wi,Z!wi4AO!~-$j!w:4Qbj!w;:!}m7h!}m1k!t''!}e2k!8Eo+!w\%!w612;Qbi!}]%l!w@5!s9,!v{$Qbj!v|$SbmO2Sbn!w&>!;kV-[O1!w4$NQ!#=TAbEO3SboO3SbpQ1{Q!0|D$XO2SbqO4Sbr!w0/!sy$!{0'!{]$sO2QbaO3Sbt!#<o2!-WS1!w6'aQG7!#<e$!@Z]$X!#?1-!s_'O2Sbv!wR4!u@/bo!s3,O4Sbw!}B'!wR2w!uZ&Q!|C4!u6$xQ!|C/!:+l/Sby!|C&!s5&z!x3,@!x3$pQbEO2Sb{!#<l&!/Q9+3!1&H+!uE&|!'2U&b}!x`/@Qb{Q!s9'!#<g+!#];$Sb~Qb!/Q7%by!}5&!sv%c!%~^%b!172$7Q2=Qa|Q!'1y&Sc1!y<3Sc!s'$!{Q$!'_#/G!%MO$!#DR']O1f1QW2O!$,a%f!$B5&[O1O3Sc!4#P'!s;$!/@v&!sv-!;kX1aO!;kX:`O3Sc5p!'$?$!$SH&13>!s+$!:iG&16Q!/J-1QUo!t01!'$m+]O!t8$!'%<$]O2O3f6!+Rk$!:jG+f3f0f2f1O!#Tk$qQ1YQc4O1Sc6eQc6!1%G+!'-J$\O2Sc7!yf$!t>-f4!/CQ,!&u|$fQHFO2Sc8p+01Q!;lg-_O1f3Qc8!;lg1WE!;k:1G>O2Sc9!'&B$1@Q1IQ!s4+XQ^mQc!6>]+!#J8,WJf!;j10WLO2Sc:Q1{Q!v}%_O2Sc!-Z6%c;Qc:O!;kV,b!#AG-`O1QK@O2Sc<!#B5+b!s@%!xv'_!#3P'G!si-c<O3O3f6!;l/<bO1O1Sc=!%?u$!#D8+vO2Sc>!y88aO3Sc?!tM&Sc@O2g034GSc!#8k&!-=F+a!u=/aO1QMGO2ScB!u:&c!s=%2ScCQ1NQc!-hy&`!uC+H!sy-cBO3ScDO3f7!%U3'3a!#3?$NO2QMHQaiQajQakQ!$&K'!sL%!&C|2!s;$!&C|-LX!#g[C!BpqM!+}=%c!%4I2anQaoQapQa!H#Q,!#6_$!,8302ScF!u#0!sM'!,TR+!-E+$cG!u9+!#U++!sP$!+am+!&|A$c!H}p0!uZ4!s^'!'#m+!$H=$c!?ohFcIO2ScJ!#hoU!t3&!:623n!wc-!$0'-!6j:$c!-e72c!:6254!;:,6c!:62;!$Gt$Sc!/tl2c!/tl&LeO2Sc!;@r8!$<-%c!%64+L!6^u2c!:hr1!sc-!#[u$cT!t|5!%|16cTO2Sc!7R02c!7R0&LjO2Sc!7R0,b!Bq7:!0JH,!&u&$cYO2Sc!Hn22c!E^]0Y!0zs4c!@@/0Y!'|d2c]!$25-!t;'^!$281!&u5&!tx/!s>$!&qZ$c!/zB2c!%yz6!5rM6c!%yz0X!,m;2c!%yk&LrO2Sc!%yU,X!:5I;!&uQ1ScdO2Sc!+,l2c!+,l8!&q_2Sc!+,l4c!+,l6cgO2Sc!+,l2c!%x%&LwO2Sc!D4d8!t8'!D4d=!&Gm%cmO2Sc!1,D2c!6j]7!s]$!&D}$c!1&N4c!6j]6cpO2Sc!6j]2cs!$4O/!tX&t!$4R2=!y95!s>$!&DG$c!/{h2c!H5u1!sR$!5966c!5u:6!sU+O2Sc!I|62cy!#q~Z!$4bD!#qMD!$3GD!#qMO!$ujE!$5d'!#q4~!#q4jf4QL!$XI1!s+2!#q&p_!GmO'Fp!&z34Q_[Q_ZQ_Y!sK5UO3Scz!#Ml/_!Gh['!{T$!#MR0_!Gi='!sC-!#p#2!&P`/P!s;,!tb-2Sc{!{F/Q!#p#-=!#p#-=!t?02Sc!Dt^=4!>4:$4=O2Sc!Dt^+!&RK$G!sj-~O2Q_uO2Sd!#TB%!#p#'=O1Qc|Q!s>'1!#N<&c~!#4^5!u@%d!s'$2O2Qc!Dts%c!>{1%4!>,_2!uD%PQ_!Gn>5!st$!tv1d3!#pD<?!vn2d4O2Sd5O2Sd!E&}7!xh%!tS+_uO!#pD&!&X,+!wj0!#E#-!xA'!wN'fKp!?j~%3Zp+02N!#pK~!#pKj!sD$RQOxQ1y!#Ie3cDf7O4!#J6/f7O3g035aSd7!sS5f4O5O!5Vx'IQIEf!7Q8$!#kN'!1mN&!t?+!t'%e!t0$O2Sd!BU[&bO!#K5&J!wE%!,Ds&!sn%cO1QY:O2Sd9O3Sd:f1!tw+!sr%f1O3Qd7Q!sw0d:f1Qb0Qb1Qb2Q!$/0'!#KA,Sd;!#KY2!+$d-c!/-x2d!H@R1!sX$!+$g5Sd=!#:k6!sU'O2Sd!%Z>1Sd?Qb4Qb5Qb6Q!$/c'cGO2Sd@!tr,c!Fj-+c!/cp2dA!#@x7!-AS,!'Dp$d!6w04d!6w06dBO2Sd!0GF2d!-7cH!+$g2!#JX+!u5'!@I5C41!#OUH!#Is,d!:_A8c!++r/L!6+9+cV!tS?!#J=,!'?_$dG!t^Fd!wz$!@@i8b>!tW/c!%Yb+Y!2`PA!#5G$!#Fp+!#H^$d!#P#FdIO2SdJ!t^8!ss%7!wr2!t0,!tl&X!?]u?!sU$:!wrB_!+0@8X!,\x/c!$\e+c!;-4B:p!':D4Sd!B+8FdKO2Sd!+348cl!t^0!,^X+cr!y@E!tW$!#G,$d!IL:FdMO2SdN!w`9!#H:,!#HO1!73n-c!Fny?!sU$@!$sdM!&g^$d!#T-1!#D/:!#DGJ!s%G!%VY0g037@SdP!s@$!%WG$!E~n1[Q1[Qa<O1SdQO1SdRO2SdSO!1Le&aA!s/&!C<G+M!-iH,kO3SdT!%V6'!%YS%hQ17Q;z!%\7>dRO1SdUO1SdVO1SdWO1SdXO1SdYO!#41%Z!sw+;z!4EY&i!sw$!+GxE!s%2^;!s|$!s$A2Sd[QdZ!uD2!HQp%37iSd\Q17QDpg038J!sB$!#sw$!#B6+?!s9'UO2O4Sd]O3Sd^Q!vo/=!wO0d^!4He%!s4'8L!%Y~,8!|p$_!xC&!s/5!%]z1dVO2Sd`!%\y06O2SdaQX4O!&0n:!sX38O2Sdb!&0O%!sX/!tF<XO2Sdc!su'a!z%3[!x9,!&2&'dT!sF,!4Ju5Sdd!t::YO2Sde!sl'c!u:9dUO2SdfQ8J!s|2!4MR&!s/,!t64!t'+!sq&W!&3u'df!/A_0Sdh!sl'!s/>_!w6<dS!s/&a=!t#3i!sd'i!xk<d_!%`fh!$Gk/A!sB6!@O;$AO2SdjfA!+;G,dkf!sD'?O2SdlO4!sF/!@P73!su/=O2SdmfA!s5&>O2SdnO4f6QDL!HY9,?N!sI+<O2Sdo!%a?$f!u:A?L!%b]-6!tc2!5^L6!ti/@O2Sdp!s[/!s2G!-v-~!-v-O=s!/F?WC!1G`-!t^D!$hXU!9kn%!3u>'dq!%,cF!%_%+!%S~C!%`F]0QV!>Wh$dr!,R$/!1[&E!$kZ[dr!$kZGdrQ!:kfm!%c-'J!#L2%s!-5;+<1QB]O3Sdt!yU4!urnSQ!7B%+0!%d]%!y%+uQ:A!uXb!&AO'C;O3Q8VQ!%lIb:B!t?A!&^0$!57F+dv!u8b!2Y<$!&BZL!s=9!:sY-!uO9?\!tVAM{!uO2w!1_Ac!7&,%R!uQm!u7@z!t<0O8!#3H~Q20QA[O1Sdx!|h%yQ8V!&[\+O6Sd!;K]f!2d-+d!;K]`75Q8VQd!;MK'd|!suC!/#0~!/#0E!|BF!;M{+d}!%fi\d{!%fiK!2cerL|!z'GdxO2Sd~Q8V!#8f0!$yA;!uy;!%mO;!1aO<!#8'E!}#+Se0Q!1aa&!#:Xcdt!zn$~!#3AI!w>Q!1cr9OO6Se!4#@X?RQ8V!&NV-!sjV!%n~$!C^J`M{!%oj0!%#{D!v&:PO6Se2!y{?!s^9QO6Se3!xoI!:z+D!:yW~!:ze+e4!uD;RO6Se!4=vE!4r,,!#9K9<3O6O8Se!$l1'!s$I!%pbz3Di4:5__x!CUz$4:i4;!s5$3!s5$;i4<!s5$!&MM$<i4=!s5$!&N1$=i4>!s5$6!s5$>i4?!s5$7!s5$!$A`$!%qj~!%qjq!s%74jQUy!#ac$f=O2Se7!#ae/16Q1If4!4a,$Xf!9Wj%!$Ew%Bf3!1im/6Q]oQ1XfC!1jc&!sL$C!/6;$!;QR'aQ!CVL$!#{v$=f9fAO2!M_c&fIQX!%n=&!/6n$Xf;!/_i$6fMQ1XfB!1Az-!#c%$!O:6$Xf=f@O2Se!7'g$=!%qI$f!,LG'!t]&JfD!u'-Se9!%p$$I!t~+?f!Kug'!1hs'!%px$fVQ1IfKf!Dcl0f!EY@$XfAfKO2fX!s?+QR[Q1IfL!%s5&e:!%s5+F!%q,$!t?$KfD!+{`'XfC!CYb&[Q16f\!#~|0fGO2f]!#zR4PfI!tK$!u0,!</}+fIf!9]>-fJ!%QP0fK!'{f$e;Q1IfH!;%<+!tT%!+Rp$XfEfHO2fb!uS,!tc-!2VB$fI!u_+<Q1IfG!s>%!sP0JO2Se=ffO2Qe!<;c%fHfI!-wNH!s+~!s+@!%s|_!@o9$4:!s+$;!s+$<!s+$=!s+$>!s+$?!sb$!%tN~!|8%!#l2&!,5@$_!/]</!+$~4!sB3U!$'v+!$-0&!+$i1Se>!#m?-Q!$-0->!$-0->!$-0'!#ou$e?!$-0=!?80$4>O2Se@!$-0+!3rY'!sj'AO2Q_zO2Se!?q31!t=$e?Qe!?q32eA!$-05!'Vc%SeCO2Qe@!$-,$e!,0L%!t:%O!$-,,>!$-,%z!$-,5@O1!ts3D!$-,<@!vk3EO2Se!-a@,!~P-2PQ_{!vc0!%u>,!s@%E!s@-!uj$!'ZM'!'\VI!'ZM'!'\&1!'Y|,!y;0=!yW2!$5i$!sH&E!sH7cz!#sj&!vA,!s80!tx&Ip+01eQ2wO2fT!%9s$!s8%!xx-P!v&,!$0e/!w>&GO2!98h$K!uY-!%tq$!uF$p!LE9+!sA$eC!xN-eG!tp,!t5/!{j,:!s0+!x9+_z!zg4=O1fLf4fKfQfSfVfXf`!/Df$Ap+!L+A%kp+03gp+0!t'$!up%Qp!2pK-!$xp$\p!9ys&hp+!CDI$!6%g$XOipB!',:~!',:hO4i4@2HjpB014!+w9$1p+03Of7f6f0O3O!1^-$!=CS'c@Qc>O!BC$+3!3WX1!$Z<%!sB:X!s5,!sI,O2!s]2!2|P1!s],!-NZ+!+\q$!$Zc'eO1Qd9Q1N!$2x2O3f9!$Z1&!s`%!>/k1Q!C?R%!$4b&f!t6%2Se!8H2&!sW$!{O$!G9%%!+ZU&!$4b$dO1QWVO2SeIO3SeJf:O4SeKO!C@80eKO1Se!2'2&IQ[EQ2P!s<&M!#=6+PQeM!|E&e!<A_$e!#=T%!C?r%NQ!tf0eJO3Q!sg$!t&%!,Ca0!sn$!$gd$!uS%g!um%!$]`&d!uP+L!uP&g!uP/eO1QLWO2O3f;O!45O'!#?-,Q3Z!t&,h!v8%2Se!Fiq%!$8%$!t,$!,Y^&h!t,/fO1QLXO2SeOO3SePQ1!CA;$NQ!sh0ePf<O!%XP$2!tT%!#>P,!#5X+:lQ1y!x20f:O3Q1yQ29!$d1'Kp+03Qf0f:f9f6QKJQKLQKMQ!<p}+!$8j,!$9#1!+_H+UQd!JPz?!sU$i!$]ZMi!vz%!uN-5QKQQKUQKWQ!<pC'c!Gja/c!-e++dD!$0RE!,SD,!$Zw$e!;keFe!;keX!t0&R!$8g14!&bw-d!2cu2e!<DH54!;e@6e!<DH;!%4^$!u#1Se!/E/&LBO2Se!/E/,cT!t\,!2d+2eW!$2Y6!t3$!%6z$e!8gd4e!'W@6e!3Se3Se!'W@&cY!xA/Y!%d%+d!;pg>X!%Fs@X!=Dz9Jp!$8='!$8R1!+M2+!$7g1!$8R8!@vSB_!H,m8c!%N4/c!%N4+d!@pdF4!4:t'!$JP%e!=IxFe[!z~5!t[%!+/x/c!1Ti+d!,Ex>d!uoAd!t:9!$7u-!$821?!{w/!$A`?!sU$A!$82M!Ab45!#WWM!$Y@2!=Drf!/8FrAY!7rD?Jm!>t5%!tDq!/9ds!7D_E!/nA>!/9d3!=DY~!=DY1B!%eaU7QA`Q8rQPjQPkQ!=CS~!=CS$!s+$!%N22!|7&J!|7+Se\!#Jp%!$ZC'!#NT-?!#NT-?O1Qe\!&/<>?!s],O2Se]O1Se!&/<%e^!tE/!#N}5!$X<+A!#UV-!tU,!&/<2!sW$!&/<2!sl:F!sW1!$^J,e!&/<+?!$^J3e!&/<+?!$^J;!vW,!#W@,!tV12Se_!#4M-Q!#W@-?!#W@-?!t?02Se`!#W@=@!#W@$?O2Sea!#W@+!4Hu'!sj'bO2!x#$Se!?CQ1!xA%`Qe!?CQ2e!?CQ5!x$'SedO2Qe!86L%e!91t%!t:%O!#W@,!uA$PQe\!#W@5AO1O1See!tv/!#W@<A!vk3fO2Se!?eI7!x_'!tP+e\O3!#R~-:p!wd3QeaQedQ2FQeefUO2fNp!D,y%!#RD$P!93-~!93-Rp!%O]=!%,O'fO1f:!%&77!Lr=$!#ON$hO3O1eSeiO5QeKQd7!#My2f:f7O5!9Tc&!0tA2e!vl'!#RB$p+03O!#K$'!s{$!|X'f:!#N6+!}I,PQehQJSO!3:H0f!zz'!,/N%ejQHeO2Se!?ae+!sy$;!#M@+!sy/\wQIcO2Q\zO3!#S++hO1QeO!#Mx5O3f<!#S+$!s{$!@m4&g!s{2dQ\;O2Q\g!9}[+!sN$iO!%4s2^!3AU$!wP+!Cs4%!38;8!Cs7$3kO2SelQM!+l{%!9m|'!t3&kO!%of$1XQJx!|Y,Jy!=x>1Ji!tI%!uk&!&WA&!#Q&$nO!/7r0!8lP&em!#R#'40!s?%!tF'mO!#Q|&U!sx-emO3O3f4O!#h2$=i4A3HnepB114!341$!%7,3!#C%%!vP'!#C~%!v_+J^!vQ1!,-Q/Q1PQ^{QKX!v:0!v8,!sP,!vB'_2!%3I5n!#d7+!&1S&!vV'SenQJg!tQ$!%2|'o!vY/m!vY2!,&3%SeoQeo!#T#%o!s?%2Sep!y|$p!t:,!vb&T!t%-eoO3SeqO3!w0-cKQcMQcNQc!BEX0!'4V2Ep!#P]1!#bJ-1O!#Fy0!#TP74!'4VBa!HHh2cQQcSQcUQc!>fg2!%zB,!1iW&!ty,!sJ'!%_O+!8m]%!u01!sM'!+z\+7!w^%!K|MC!#QL'!s^&!$ak$e!&QoFe!HI?0!#U6I!#PT3!s;$9!wT5!s>$:!wTC!#OE&!#LIF!sR'O!#N%9!#TU,;!wP6!sC+<!wI9!sF+!#Pr%t!wBC!sW+!#iV%!'>@Feu!u4:d!?O</e!,r:+e!=o1A!#>]$!+qs+!4^k$ev!t[Gv!vi;!sp$AO!#V-5B!xX-_~!ti?!sU$!AG~B`1!x:;!vy%!+u83!|k6!+tg5!|k7!?p3'!+Cx%ew!|kI!?nq'!+A$%ex!vyGx!zdA!tV,!zd6!t;,!zd9!sF$!+De$ey!zdG!sW$!+@l$e!BphFezO!#Wu>GO!#Wu5HO!~a4!s>$!'qq%!tq=!sL$!?a`B`!&D-21!#WQ7!-~_J!;A3$!&>y,!-~TLIQOCQO!%>u$!#Q['!#k8'!#9U$!v&&D!s2+!su$!#Gc~!#Gcd!$}V'!#=P/eq!#=7+!$|~'!#>%$!s?-3Qd7!s^=f1!%#&0Kg!%#&+em!{K$!$~{041!#>5$2Se!-4H&n!#?+'!&p~&1!#@/-o!#@/1!&q\$2O3Se|!%#/+!s~&f!u#'!t'/e|f1QeRQeSQeTQ!#g^'!#?;,!#?h22O!#?h83O!#?hF4!#m:L!,9r&!{f0eVQeWQeYQ!#gw'e!K^v/es!#5^:!2hG02!#5[H7!s[+!%B#$e}!#3MF}O!#?HV:O!#?H5;O!#?H8<O!#?HF=!#?HM=O!#?H:e!4@c/eu!#?&=?!vyG!sT+!$,C%~!vrG~!tk;!&oI/ev!xm6lp!#;M/!+_2$f0!xpD!s^$D!#<T0Sf!vpGf!sP$!#?K>CO!#?K5D!x[5!#;w-!t{=!#<$&!#9B@!C$98ew!v_0x!|N;E!v#+G!|NM!,3z1Sf!KhkFf3!xZ;!-g&/ez!#>e=I!zGK!sT$!+0t$f4!tkG4O!#>b>!4V52!#=|&!#>b7KO!#>bFL!#ohM!4VD5!#ht:!s%J!#>>&!s%=!$vJ2b!s/&T1!$zO-Sf5!sP<!$z>'R]!0j4%!s[+6!s[&!s/,5!$vb2!$vBE;!s<87!$u/$;!$uvC?Nf;!$tp$!3NQ1!$t|&!BG01f1QOOO!2J5ZdqQ8`!#qyD!=/yE!#pi;dwO!$qrw!$X%$!$qbdduQ8bO!$m5Z8cQ!$l`F!$f{D!$fND!$eyr!7O`Y!s@;BQ!$eLE!'QV;d{Q!E7L&!u\C!$eLu?^O!$doV!$h~?!s@9e0!4GN'!#|&t!3Ia?!s@:!$fj<X>!$aeE!$dN<LzQe2O!$a/~!$a/Fe4Qe3!tP-!$_WD!$_I|!s>$!2{@~!2{@3i4B5__p20pB014Bi4C!s5$1!s5$C!#=8U!s%/Q!#=DC16Q1If3f0!<Z|%1Xf3!6g[%f>Q1Xf9!8oW&!#qv$f4!$^g1DT!7S+%fCQ:!$\j+@f=!'QH/!C8-%f9fBO!$Zx&!02#31IfAf!JPt/!02,%1Xf;fAO2!023'16QaQQ1If!OUy&Sf7!$]&+@f=O2f!=[,%e8Q!3H=-QXGf!&9s,!tY&!$^S&!$^B$fXQaO!tS/Y!t?$Pf!&%S%Qf7!t5%B!tY&Mf^!s<&!u[$AfB!$[O~!$[O:!$Z}e2!2|7~!2|73pB114B!s+$C!$Zw-LO!75l/!#Lj-!0+k$f!=v&&!#Gq%!$-%0J!$-%-JO1Qf!=v&?J!s],O2Sf9O1S!1IL%Qf:!tE/!x~'!t9%Fp!,#~/L!$-%3J!$-%6!sW$!$-%2!sl:F!sW1!$,,0!sZ12Sf;!#Ij-Q!$,,-J!$,,-!s^$!vZ,Sf<!$,,=K!$,,$JO2Sf!<8g+4!0nB'!sj'>O2!w'$S!'Z,%!$,,+!wE$<Q!s>'1!$,,&f>!#Nd5!w++Qf!AOk%f;!$,&%!2FM'!$,&&!u>$PQf!,pz6L!$]D,!y8&!$,#:L!ve1!s$3!wQ&2PQf9!vW0!$];,f!&s\+!s@/!tu,!;HS'IQ!zw+I!zw7I!zw/I!zwDI!s],O2O1S!$mT$IQf@!ztBI!zt>I!zt7I!zt7I!zt>!sW,!#QJ$!tv,!$^B$!Lri%!sE0!#Ru&fL!#cX'!xT%!wx%!w#+!uF&K!vF-!$^=$!ue$!t'%!#Vm$I!xt/!|F/:!s0+!xs+f8!{C4IO1fLfKfVfPfNfdp!=~C&!8~s'!0?'$?p+02Xp!$Us%2[p!5e6&7p!&Ox&dO!#hj$!$]a~!$]agp!$][1Wf9f4O2!$]Y%=!sE$A!s2$!&:j&?f1f>f;f<f8!sL&Ii4D3Hil!sS$D!+Ej>!;{0'!B'd9!#:v$!>#T$!>#zN2!ts2!uF$2QbreQ@PQbtQc!$14&b!+RO$!zx%P!#jh+ZO1QJ>O2SfA!&IR4f0O2SfBO3!s~$i!/dN/!#jN,!&C=%fC!#jQ1!&PL&XQ1UQa!/$T2f!,5P1!sX$!>Rc6f!,5P0^!8i{2fF!/f'/!tg%]gO2Sf!,5F,^!<Wl+a!1zr2f!,500Y!:8~4f!,5%0^!?q%2fJ!#ia@p+01L!#^_,p+01!INg1p!&;7$!#^U<p+!O0q$!#^PA!sM$O2Sf!L2S2MKQMMQMNQMPQMQQMTQMVQMXQMYQM\QM^QM`QMaQMcQMdQMfQMgQMjQMlQMnQMoQMrQMtQMv!#a,/!&kF$!#a,16!xe-^H!#`vC8!#`vM!$-n$fL!#`yf!{q$!s%U!#`[1a?!0eN+SfM!#`<&M!#a'3!%c@<dQO2SfN!%\H'!%\e+I!t3,!%bz<d`O!%b=3d[!s=$!sW0!%`#%\Q17QL0Qd]O3SfOQ!tG/b!sQ0fO!JB8%!s4+!Eyi2SfP!u^4T!v-/Q!v-'!s/+P!%[16!#cQ>!s+-dofB!#bg,7!s2-!9jt8BQdp!JBR32!#d_=BQdlO4!t40B!#d;+B!#cu3!t~Bjf=!sp1!s285!tS4!se&n!#e73!%[7BBO2!t5<!s2/!9R<&?L!uK3O!%[A~!%[AL?d!52>X!=</&O!%[AF!u?~!u?%8W!u?[!34E'!u?H!%ED?sQ8V!$-z-!#]RWdu!+7m%!tX^!+oX$!%WkL!%J]D24!/9#$2SfR!t&m!%Yn$T4Q8U!%Yn$fR!s}pDq!%Zmh!%XDB!+H$$!+vD'!t6F!s=9!?aw-!tX:]!wtJ?!,K2$fS!th2!%Z'g!,3~K!#rAV!%XS$fS!#rAL!st?!7sf$!8$0+fT!su`!+Fr$!%XP'!srC!#l8Q^!#n3n?aQR`!#qRC!#mS;fTQ?!2+{k!u~QIV!wKA8gQ8V!|}1!so:U!#ogW!s@:M~Qe1O!#q|K!u9@O@Q8V!,'cL!v^Q!%Sy<e3!s@<5!s@;!u>@fS!%V%0!?lWD!%S'9SO6SfU!x7?!s^9TO6SfV!wXJ!uWV!%U=$!?rB'!sSA!?o]$!=V,j!%uS$!Icj'!uTZ8e!vY;UO6!s|E!+Il-!t{?!%rm$!<|D%Q!%r~'8g!%yR-!#w&@!s$3!#w:~014:!s+$;!s+$<!s+$!#\{$>!s+$?i4E5__x!4A#$4!K7:$!#wm~!#wm-!#SiT!#Sl\!$RB0!#wA&XQ1Uf!/|c3!sQ,!JXr$!sP+!%69215Q17fCQV!QQx%XG!5B`$If!P^x&If!PI@&!#ik$=!#w5%F!#i~+=f<!%We/K!%S2$!50&$!#w&$N!%U+$!4>u,!tp%fBO2Q!%V}$@!1f|$!t_$J!%V}AJ!5Ds&!uQ%!%V}+BfJ!%V}0!#j[+fKO2SfWQ1IfKQ!4Bo2GfDO2Sf!:^y%fCfE!%W4,DfGO2SfYQ!%W7:HO2SfZ!%W:8AfBO2fDO!%W:-faQ16fbQ16Q!%Vp$I!1-j06f!'/w$XfFfIO2fd!uF,e=!uv$!#{A'[!%WW$!3wu%fWfhO2Qf[!#c^-fGfHO2!%W/$P!QWm$O!8O`n!s+e!%V[~!%V[,4E!sh$!#{-~!#{-,!#zt-8!#zt0c_!#oJ%!4<FHc_!#ri&!4;r18!#rC9!$QW+!6RL$!4;?;!sE&!':T+!sH82Sf\!#bL-Q!#yX-6!#yX-6!#v#'!&ob$f!B0{=4!B,=$46O2Sf!B0{+!&N>$G!sj-_O2!uy$Sf!+0n26O1Qf]Qf`O3Sf!/3}'!#y[$_QW|O2Qf!B0a%f!:fy%!$mU+!#yD&!u&$PQc_Q2=Q_MQd!2G&,O!#xV/Xd!uU0!#xV,!s@%E!s@-!xV15!xV75!xV/5!xV0!3_n1!xV;!$nt03!3L@%!xY/!sH4n!#8h&!w$,!s80!tx&Ip+01]!#wO$!%Vi']!wh/P!v$,!#wM/!w{&b!%Vi%fL!#wU+!t[$L!uG+!sy&!v&+!#wA$5O1QdJQW|!{t-!zS-!$Yw+!|g+c_!tf/H!tc0!t2$O2Qfb!t},f4f:fNfPfUfVfWfX!2<m$bp+01cf|p!%W0&!uy$kp+0!6Xf$Sp+!4%[%Gp!<j\&cp+!AV#%PO!JM=$!&bw~!&bwg3}!s+$~Qb`QUGp+01@!#ts/fCQfDQfEQ!#sJ1fGQfHQfIQ!#r6=!%O8-!%MX-K[QK_QKaQKcQKdQKeQKfQKhQKjQKnQKpQKrQKtQKxQKzQK|!#p]/!&~q$fc!#p`2!'v7%!#p`$!0V\2fd!#pc5!;7m6f!,ti0^!E2n2ff!#CNJ!+I-T!#LS:X!9Hi$fg!#T|C!8LjD!+lxC!:Q:,!IL}\p!#HAX!#GHJ6Q2lf4O2Sfh!:Q//!#<>%7H!5c]%f!<,V%!=-S5!:Q2/!=-S$h!8Zl'fjQ!IN?Tp!#?0W!%A9'L!;z4%!'~?+!#8h-4!#8h-4!=sTC4!s],O2SfkO1Sf!P#k%f!P#k%!#;=&!ug%!3pk0!-}H03Sfn!t[5WO3Sf!;Jg'!u0'!&w~$fp!#9i/!su4q!t<5!s]$!'Hm,2NQfkO!$kt-3!sC-P!sC&D!sC1!%A92!vi,IQ_J!#|h0!#@?,4!#@?-4!s~02Sfs!#@?%_IQ_HO2!w@$Sft!#?_14O1QfsQftO3S!D}a$_K!#?8+!s{$PQL!B][5!t^$1!wv/!$9V,c!/>c'Sf!Hl{/Sf!2Tx&!t/,LmO3Sfx!#=A%[!$5j%:p!%/R&:!wR4!sN$fNf~p+!@7n$2EOASf!8^u$!+',~!+',eSfzO6QLEQbuQc!%bN&bo!=ta%!'cm2!'R:7f0O1Qf!'W0&!'R:8!'T{C!sg$Sf{O3QfAO2Sf|!'Rd3!s9'!'RN+Sf}!s/%pB!=q7+p!'];,!u6-f0!u16Qf{!u2'!sq/!'WB4!so-!#@V'!u#$~!t/-!so?|!so0!s]-QfA!v[@f!'%e%f0Q!'f'+g0!v94g!'%#/bOf0O2QbfO2Qbm!{Y/!ti-@PQ!'SW,p!$<9&@O3Sg!-[7,bE!'Ug$g!~M$!'R|$!'RV0!'RK+|Qb|O2Sg3!'R5$g4!tv/!sO$!s9'!tv&~!sW&5Qc0O2Sg6Qc1O2Sg!#T4$g!uc$9O2Sg:O2Sg;O2fcQ@PQg1Qg!7]%%!u%%2!s<$2Qg:!0F#%bE!s:%bxQg9!#Bh~!#BhWfcQfdQfeQ!#A?~!#@x~!#@x8X!#@x~!#@x\!#@n$fiQfjQ<7!#?x~!#?x+Q!#8N~!#8Nj!|/$zQg8f!4eG'!7qP$!#4-1!'[W%Sg<!#3~4!+#$/bOQbMO2Sg=!#4&+Sg>!#5f3!t56f!#5&3!s8$!sc0@P!#3z-!+~O'@!s90Sg?Qg7O2g038k!s@+!~`~!~`{!~]b!+n~~!+n~RZO7Sg@!~|~!~|1!voG!+n54<!3Ai1!~{wf0QfmQfnQfoQfpQfqQfrQfwQfx!#E:T!+hs~!+hsiSgAO3Q@PQ!}J$g03:J!#>H+!sA'6Qc1!-b-/K6!s/&bMQ!-aGAig03;hSgBQ!3Py+jQZi!3Pj&gC!3PjgiO<SgD!sVLgCO<!-bdEVrQg5O3SgEeQgE!'h2%K6!t2$I!=sR&p+01!%^%&!+IB$gF!'ld%!/tw$gG!#5v'1!2Mi&!'x&/3Q1IQK6!#78$1IQW0QgGO2SgHf!5--&gF!sV&!/ra$!#7K%l!$RF%!t_%QG<!8'`-!&mZ$!tH'!-;h%UQ2!BMZ&!$Sp$gI!sc+f!-;G'SgJ!t1'!#i2-!s_-3SgKQgJ!y+0!sR7!uU$SgL!sI&^e!yFDQ!yA&j!s/,ZiO3O3SgM!yA?!xlOM!xlHgKQ1=QW8!s+&g!RMZ%e!sE3W!2S>$gNeQgN!vV'=Q^eQc7O!-?q&G>!v},!sJ&!%eL'!/v#+!$X4%!sX&!sl$lf!4;O-!yW+^e!Q386!sq%!#S^%3!sQ-x!#w|$!s|,!tL,!'q>/!#KF%+02!0Ra&^l!t7%!u&&!w5%IQUv!#Lb$!sm+b!sm+!/7/$gO!u,-`AQ1PQXw!#UJ+Sg!BCT0!/4O$gQQWLQJIQJKQJLQ!@QL+E!sJ-R!$[b2!67&%XQ1UQY!>2u2g!D~<6!?Nx6g!&1V0W!'dn2gUQJPQJTQJUQ!@Q+'W\O2Sg!&1S,W!0G}+W!6hl1Sg!&1S0c!@+c4g!4Zp6cFO2Sg!4Zp2gZ!#A90!%FD+!'I:%g[!%FG1!%f},UQY!'J[2g!>uD1!sX$!@Oy5Sg!-aK0W!5hE2g!-aC&MRO2Sg!-a<,MU!tM,!'J=2g!'f&0L!-hx4g!'e{0W!'ck2g!'e{&MZO2Sg!#jW,M!wZ,Y!4er2g!#jP0L!'e>4g!#jI0W!7,`1Sg!K{t/!'Ia%g!K{t2!%Nr/Y!3Rd2g!E#`1J!#?F%!t[5!-_s0L!2]S2g!'fh&MhO2Sg!'fh,M!/>:+Y!E,J2g!-_N0L!:VG4g!-_G0W!0fD2g!,=O&MpO2Sg!>vS,M!%Ot+Y!+yr2g!E$F0L!JKP4g!'gG0W!;O22gr!#pC/7!wC%s!#pC2!'JM-!$a:-!59H$g!:_22g!9s-1!sR$!'Jb5Sg!;Rm7!sU'O!%D51Sgw!#JiW!2Yw~!2YwY!#pB~!#pB1!vPG!2Yw-!#o9~!#o9$f0Q_VQ_RQ_QQ_PQ_OQ!/j&-2NQ_TO!#kb&8!#lA3_!0ey'!sC-!#lA2!$,E'1!$,s,!'sY2gx!z&/Q!#lZ-8!#lZ-8!t?02Sgy!$,s=!C'n$48O2Sgz!$,s+:!#=u&!sj'{O2Q_SO2Sg|!#U<&!tJ-gyQ!s>'1!$,p&g{QLxO2Qg!0E4%gx!$,p%!$'l%Sg}!sS$H!u&+PQ_S!#ma5:O1O1Sg~!t_/!#md,!%$<1:!vT1!s$'Sh!0$3,!s7%!2]Y'!tP+_SO3Sh!?N|AQLxp!&Yw&Cp+03Up+02I!2Ws~!2Ws_!#B=-gRQgSQgTQ!#@l1gVQgWQgXQ!#?M1g[Qg\Qg]Qg^Qg_Qg`QgaQgbQgcQgdQgeQgfQggQghQgiQgjQgkQglQgmQgnQgoQgpQgqQgrQgsQguQgvQ!#5iI!#5l5!4YCD!-hPD!+hKD!4q^O!-gs&!'uR~!'uRV!-he$!+g`+sf!'uR~!'uR3!#6&3h1Q!|cD_SQ2FQ!~C+7O1O2fU!|r3!'o<~!'o<]!1L7$2=QgPQWLO2!s1$Q!s1$!-h|-HSQU!A-[&!+<&,!78Q'!-CB$h!8,Q-h!79a$Sh!6CT-0Q2ufB!6CQ'!sl%c=!#NN/h6!#5y,!tD$2u!tZ+h!#5N$I!2/Z$!s},!#SG$h3!7:}$2!2cx+Ux!#61$7Q\pQ!to,QUxO3!tV%h7!t//!sa-V!-kf=3eO1O1Sh!&d<,!#7w'HcO2Sh9!483&!tu/V;g03<RSh:QV;!MD[$!t'-!6`:'!#PN$h;!6a=%;!uz'!#57-!1]^-!#3~8!AjXa!-bG-!8@m&h<!s-$!$n59!$Z[?!8'z,aHQh<!>SUQ!#3&&!-\W&1f0!w#-Q1I!:Ce$2uQX!&#=2!%yv+\oQ[Tf!31d&!}C<i4F5Hle!Nn3$4F!s+5Q1IQWL!t>&!#VW'a!#VW'!/g='eQc5!0e$'I!/We1l!|H&!#XV4l!#XV'!sS1a!sS6c!R=G$Q!#X9&Qc?Q!#Wy$!&?V&!sc&c!sc6VR!sc%!<l[$h9Q1=!&>~4dO3Sh!>UP,e!u^+!/eY'!'xm/d;Qd<Qd=Q!'w21d@QdAQdCQ!'uR2!#Uh,!&;|$!#Ue1!1;%5!s>$!1Md2!%u-73o!%09Ac!'o%8L!,NH/L!/oB2cR!tI@L!E=h@LC!tB9!,F}/L!,Jv+b!@b>>cY!uVA!KRK8!#:_$!%4:2!s;$!%4:-Y!7B:?J!#;U%!tOA_!uc9!7;y/L!Nqb+X!KY]>c!-Vx@ce!t:9!0{?/L!E|M2cl!x;@c!7`L@c!7`A9lp!%}&'!#U<1<O!#U<8=!{7C!sL$!F+hBc!>m:1!#B[:!s%AQ!#By1!s%G!%5,2!'iW'!-MO&!6AF'\8!%7C/KO2Sh>!%8MG!%7`,!%6y+M!%8K+!%8B=e!%8B8eO!%8B<A\!%8B$h?!tG/!-QB'!sQ%h?!@Z;%!s4+HO!%8B1h!-OZ&h!-Oc3fN!s|'E!s/&OJQ`uO3ShA!sg-!-O+&!s/,>!s/3!sy+!9<`'df!u}2TjQaAO!%;{4!'qN&?JQTl!u32!w]4f!u#'AQ!tq-!t\,!'nV=!%:SL!'k--4Q?N!H5t0!'ng&dm!-OK2!'o&18N!'kx<!%:&=dkfAQdn!'lj=!%;X>6Q!'os2!td+!'nM$!sT0;Qdp!%9>&O!%9@|6!8kgL78QL1!$s/,!t%C!tb\!%-_E!%8c%gQ5V!%8cW!%0U$3UO2ShC!uJO!$|Z?R!$vV+?XQfSO3ShD!$xl`!${BE!%2q'20QB[O1Sh!&H5$hF!tI'!'j^c!?Ln$!%9fn3VO2ShG!%9ar=sQhC!$z~$hG!s}pL1O!'mP~!'mP'?UQ!EIrm!zK%hF!#N_$!%-PN!s=:!@ht-!uW9!%<:B!HAP$!?\|-!}+D!EN#E!t|E!tb?!%E:'!#Q~&!EOK'O!'m6w!-Zh$!'nC+!%;IC!Btxa!H@K$!-Zhy!'lCs!BtuD!'kn<G?!'knK!LgRu!#5OEhEO2ShHQ!'g/-!u_=!Lh/<!&+&V8_!'kAlhDQ8VQhH!yix!'j~Y8^Q!/;J0!t+:2!t+X!'l+$!HIm,!<lMC!%<|<8\Qe5!zeJ!EPtf!vT@g!vT$S!#:v`T8QfU!sdF!+f9+fVO8!s$U!%9'~!%9'D!sb$!%8t~!%8t~!%8t;4jQ6FQ!3x'1!#WD+=!FEY$O2Q!'iW25Q17fBQ1P!;xj$!#{x$XJ!-Wk&!Ryh&IfD!%8Z17f@O2!'e1$!s9'8f@!%8Z,J!%6?$!,+j%!#c7$PfFf!?g9$!3yd$!6+O$!%8s%Af!,rU,!u0%!6Q4$Xf<!s/%IQ1=!&1^%!-1>'!u9&KfC!&3j/Xf>!'iK,KfMO!%7,&!%9G/6!%8e%!Ln506f!0dt$Xf@fKO2f!96q%Q!'i9-E!&1~$!t,$JfC!%9',B!7Wq%f\Q16f!,A/1fFO2f!Gr`,!v8,HfJO2fK!tv+a!#gL'fH!%9<$!%9/%!tB&!%}G$f!7EC-!%93$fY!%9,-fZQ1IfH!%;>'IfF!%<],I!#ga-6Qe=fiO2Qe<fl!y=/!s+~!s+[!%9/~!%9/,!%9%~!%9%17!H7a$!#aA&!&4z:!&v/$h!Kku%!#bQ&!#mf'G!s;&!$y|+<O1Qh!Kku>4<!s],O2ShJO1ShK!|~%hK!tE/!yl&_t!t<'!tQ'!$^h$_!?[x'!$2O&!0Ci02ShL!uW,O!$2O0!D&?-4!D&?'!tb'M!$2O==!$2O$<O2Sh!DK|+!'6m$!uN/OO2!v#$Sh!1T~1!vA%MQhP!$2O1hOQdNO2Qh!DK_%hL!$2O%!&{M'!$2L&!D&#%h!,975!ub$1ShQ!t\1R!#|B-S!$2R2>!vW1O2ShTO2Sh!NQ6/!#6x&PQhJ!vO0!%:>,h!&/'+!0JU+IQ!yV+;!yV7;!yV/;!yVD;!s],O2O1Sh!-`-%hV!yS6!t6&Fp!'Pj/!'l1-!tR-!&3Y2;O!&3Y5!sl:F!sW1!#;O$!wH,!s80!u|&Ip+01c!%;B1c!yf/P!{Z/!%;B,!xC&W!%;B%cu!%;B+!tQ$L!u}+p!Q&,+4!0Q>+!w'$TQdN!yf-hW!~,-!tE-!|h,:!s0+!yK+hI!t},f4f:fTfVf[f\f]f^fqfPp!1b`&ip!+r<%1Cp!HF[%!uf$!<48$Jp+03Yp!+v|&Mp!>>%&i!6Uc$Np+03VOm!#|_@!s+$!$-|~!$-|:!$&x$}i4G4Hm!Op`$4G!/WY1!?'=MQc7fBO6QgLf0O6i4H4Hre!ur$4HQgIg03=3!$\J,!9<o%!#}5$^O!$\e-2g03>LQ27!sD7!2Q4/!$V6-!1L,$h!,:P,!s>%!0fQ-K!;us2h!=ea0!sX%!7E]6h!=eh0M!%;Q2h[!2Ri/!5ne~!5ne1!#vp/!%E5$h\!#vs27!u{-f!,A+2h]!#vg5!,;H6h!@Kw0g!2>-2h_Q!$0Y5!=|$E!#MD+g@!#Lj$!5v0<Q1!OxB&5}Q!Ox%6!u5'p!5g4$!sb$!$xN~!$xNd!{9/hXQhYQhZQ!yh~!yhCh\Qh]Qh^Qh_!x<4!#qo%!'/,H5Y!%go/!xG;Q1IQ2!N$&$!;Sz~!;SzT!wv9f[O6O6!$m'%!A?6&^O!2SC$6i4I5HmxeqpB014!$4f$gHf0i4J4Hbig!s=$J!&Bu80000Qg=!0%=,!&B'/IQfBQbQ!#7`%i!2nV$!$r$$Uj!$|J~!$|Jb!2ln~!2lnf!%#}~!%#}~!%#}&!$MOW!#p`E!?ctV!$N+q!#3f@!9FK0!%qY5!$Na~!$NaT1!,uQ$!?dz'!,EB01!/xQ%!#=50!#U&Q!%%<~!%%<%!#?R+!%%F$k!%GZ0!w#$!&T>~!&T>eQ1IQbsQ^ZO!%oL+!$A%%!1tH1!#M@&!&QY&!,sZ,1!-,-4!1uB'^\Q^a!#R]'!&RA&[O!%__,B!sE%PQM!1j,'!,%G-U!%GG%p!<Lb$!tp-!2]u+]!tp4[O1QMA!tp'LP!sC0\O1QMB!#OO%!tb']!tb/!8#I%!1p1-;!tb-!1o~&Sh`!+3}-!1o%1!tB0_O1QgQ!$yQ'HS!{n-!tF,HO2Sha!tI%!8de$h4QN{O2ShbO2Shc!#;:&g03?mQh6QI@f<Q`{Q`|Q`}Q`~!6x[/a0Qa1Qa2Q!/m8'W!K5d/W!1<q+g!-dK>c!,;sFcGO!$lq1!&TIDS!&TI1!+'s+!v1+UO!$@\=p+!R>L$!tjB!sM$!tl4!']^-!'[~-cXQc[Qc\Qc]Qc^Qc`QcaQcbQccQcfQchQcjQckQcoQcqQcsQctQcvQcwQcyQ!#:%>!$8462Q^I!0Rv~!0Rv4!+d,L!$$5,!0RvmG!0RvX!,O=:d5!;E8$HfN!0RU~!0RUj!s+$!%j{%O4!zb&2=!~$%O2!0w+/=Qh3!~[$!$\?-!~k%dO!$\D,I!-$A,I!#4E$e!s>%f!@=]4N!-[Q$IQ!sJ'!t9';QVX!-[;%!sZ,!}_+H!}_2I!}_5J!}_CK!}_I!Gt;3!#4i%[!P86/J!3&/+\!GIA>J!$R7@J!$R7=!+>M%!$R70!1z>&!tH$O!Fm;?!sU$j!$N#AJ!G,J1!|A0!$G['`v!$GE$!$G<'Shf!#3^1!4DQ$!@'db!$Af$I!&9[K!#3vA!HFZ7!s[@!'[8$!#HE'IX!#FI/!#4/_!w7%X!@S5$f!@5<'VIQ!=nL$PQI\f5O2Sh!0lm3!#4M=\kQ\oQfKQJ]f7f>!@&n/!Ol}AQhdQh:QN{O1O6Qhb!$h,1N{O3O6i4K4Hnn!09n$K!#?4%`!2GK\!#C4']!#C4'!2=B'!#lx'1B!s>$!$`1%!%A3$hhO!&n6-!$}~0h!4U]+[!$}~:!t6-!#rU+!#CL2Shi!#cu%!26d'!-CH'[!#rU,3[!t?02Sh!CK3$=QV|QV~O2QMAO2Sh!E-J2[O1QhjQh!E-J/W1QV!Du+%hi!#eX-O!#qm+!t?%!#E|,X|!#E|5!s$3!w80^!w8+!-B}'!29u1M!D`S+\!ve<\!ve7!2}X+!#g#%l!#g\+!ve2\!ve/\!t?02Sh!E-U&W!1vy+!u/%G!sK-nO2QMBO2Sh!2532\O1QhmQh!2532hnQW4O2QW!/V|%hl!%HH0!w-,!-KD%M!E9s,!7%R-O!-T{/:!w;8!#He$X!#H[+!#Ho+!{O8!R8B%!$sC&p!w1+_!{O5!25Y+_!wh<_!wh7!9>q2hq!wh&a!wh4_!wh/_!t?02Shr!wh&c;!$mN6!sK&sO2QgQO2Sh!%tD1!sv$hrQ!s>'!wh,s!$wd$c;!wh&q!wh&_!wh3!t`$PQgQ!#M2&K!wY-HPO!{n;!w;'^!w#,`!vb'^q!vh8`!vh7!CeI2h!40O&b!vh4`!vh/`!vh+!$yb%!-{-&c@!%Hi6!sK&wO2QHSO2Shx!vh2`O1QhvQ!s>'!vh,w!$yj$c!+iH%h!40,&`!vh3!?9N%H!%1o,!$zh'!uq&!vw+I@!vu7!#Qx,aO1QhaO2QhcO2f0QV!=|Y0!uz%!#yE%!+4w$!v-+c!{1<c!wG7!+_F1Sh!-D6&e!wG4c!wG/c!t?02Sh!27m,h=!s>%2Sh{!$s-6!sX&|O!?S4%h}!wT2cO1QhzQh!-DX2h|Qh9O2Qh!27I%h!-DU&c!wT3!tm$PQO!@jZ,!$}3'c!wT2[BO!{K?!w5'!Ea+%!+80$!ut+d!{\+r!vy3!CP^2h!NhJ%!,o3&!vy-d!vy/d!t'02Si!NhJ&ehQejO2Q[EO2Si1!vS2dO1Qi0Qi!xm-=QekQe!T`q%h!Ngb%!u7&!vK-!t?$PQ[!8a,6f!+42,d!vW2]!-YO3!{'0!0ql'p!''@$O2Q!4961!49#'!t$3!48t&f!2FD,I!#6<+f!{J<!4PZ+IQO!DuS&i!w64g!w6/g!s~+!-?D$i!27v&OFQOGO2QOUO2Si3!w62gO1Qi2Q!s>'!zc+OGQO=O2QOFO2QOE!w//!+f-%OU!w/6i!w/-g!v,2J!D4i3Q16Q\`Q\l!w80i!w8/!9cv%!5[n,\5!{\/t!w%,!vd3jO!#305!,t_+!-?A$i!3x#&m!v}4k!v}/!&1@'!-B8%i!J;G&e!%Z',m!ur+!sK&6O2QaWO2Si!J;G1!sv$i5Qi!J;G2i!J;G&J!9eP$e!L+U%i!J;G%!t$%!wU/!th$PQaW!wU6m!wU-k!wU2K^!wS5!vH/!3:X2i!-v%%!-BZ&6Q!2An1lO1Q_1Q_4!uI2_3QJgO2Q_2!uA&!-tc%3l!uA3!tA$PQ]qQ2=QenQKb!to1!y;-m!y;/TO!y;'!2AS6!+?[1!2AS'!yJ%_:!#jU%0!xo4o!xo/o!xo+!+h7$i!-xP>!I3Q$3oO2Si!-xP,!wS,!sj&;O2QMbO2Si!-xP1!t=$i9Qi!-xP2i;QaYO2Qi!-xP%!wu+!/q_+!+#[$!w%%o!w%3!+B=%Mb!yD5!s_$!to0!vS-YO!yB3aTQaU!wZ/!uU%!wZ'X!wZ'!2>u-!2>f'!/w:2!2>f&f0QaxQb@Q16QfuQfv!t/05!t//\!t/+!/xO,!7'>'!&9[2!7&r&f0Q!&S91!wd+9!us'!$0d%!7oG+X\O2QX_!un%g}Qh0!te09!te/`!te'_!EQ654;!&;N,!%LhA!$=p+!1dJ/f!2?l6<!s{+!%P[$cnO!2?i8!EP|$4!N?p$!/|b-!,{41!$Cq%:!yU2!tc%!1WD0!,'-$!ua5=!ua-;!uaA!#dp+=!ua/!#aX%h!#nY+!tT&=!w7/dO2O2Si!#3q$uQ2=QA_Qd!2nb%!#bI/1PQh!#:S$!#8v%hTO2Si!7i,&IQ!sk'f0O2Si?O!%q50hU!tV'!tS+!sJ,!%BM+R!s}$Qi>O2Si@Q\pQ!$Fm+QhT!%B@&!sk%!$Ga+i!#eD4d3!u>$SiA!u'/!s9%BO2!v43>!v4/e!v4%C!uG$z!#r4$!sk-!,2y+!v@0d5!v$'!s_,!t[&eD!s[$!v9%D!#em1!v?%iB!v?0!,54+iD!sR,f0Qd5Qh:Qd5O1SiE!v+/!-<m+1PQiA!x4+!#fu+e!#fu1!8R%1p+01!#^j3!#fu2h!#fuH!1LW3!#ea%e!H3u/f!>c^+f!tF>!{R,E!{R+!${,$i!GM<FiF!t[:!sp%!+-u$!%:O1!t,$!ti&`3!#g>B4!MjBB`4!#g>=17Q!#f~,!@t}D!0C3E!$,5D!#ej$=s!%Hc/8gQ?dO3!s'$SiG!%&<Q!#fk-!t#+iG!'<j$!#fv^!s+$!@uC5f!<fh$!%Hx$Pf3Q!#fi$Q!#g,'4Q1PQ`x!4xn&!#g&F!s+$mf!1hm3!;7l'!2@@'!#7U-G!#7U,!yQ%`4!{s,!C_`'4EO1f[f7!#u2/!PU|E3RQiBQ!~M$d6Q\pQ!-Gc+Qd5O3!#hu$3!:yh$PQhS!#8|,hTO2Q\p!s;-!#6F&2FQ!$VY';O1O2f`fM!6Tv'RpB!0{BF!sL$8!0zfF!0{4~!0{4~!0{4di4L3Hc2pB214LQb`QfzO!GRY%!wx$UQG!&=j$@XQG7O1O6Qg3g03A9Qb|O1!sR'!sV$bqf>O6Q2PQb!%KM$6Q2N!s2%2O6Qbwg03A[!-y22O3O6O3!sg%Cf<O6!#FO%XO1!H&g$E!s4'sO!B,:&XO1fwO!@T{%!s4${O!@T{%!,A@$Z!s>%3ei4M8Hnotdone!u[$Mi4N6He_val!s6$Ni4O5He_op!s5$Oi4P6Hcurr1!s6$Pi4Q;Hnext'bound!s;$Qi4R4Hz0'!s4$Ri4S5Hzlt!s5%Si4T4HpMR!s4$Ti4U5HpR!%Se%Ui4V5HpM!s5&Vi4W5HpowM!s5$Wi4X6Hpow!sE&Xi4Y8!tK%eq!s8$Yi4Z6Hzsucc!s6$Zi4[5HP1!>Vc$4[i4\5HP1!sT&\pB213ki4]4Hhi!$V/$]!zb$l!yHCi4^3H!@_W$4!@VDD4_7!77x$!sW%_!|\?213Ji4`6Hlow'r!tv$`i4a6Hcas!H_`$4ai4b4Hcmx!s4$b!#swBi4c4Hcge!sT$c!sT=i4d4Hsz!vI%di4e:Hcnt'abov!y2%ei4f7!s:$nn!s7$fi4g3H!sX&gi4h6Hlenmx!s6$hi4i!yA%!sF%ii4j6Hdrop!s6%!,FE$ii4k5Hdiff!s5$k!vjEl4Hrl!v#%l!#3wGZ!sLH[!sLH\!sLH]!sLH^!sLH_!#59G!#6y7!5fi$p!#59,!'j/:3Ni4m!ws%!#z~$mi4n5Hmod!z@%ni4o7Hlowm!181%oi4p8!x[$ono!s8$pi4q4Hp!}Q&qi4r2Hk!s2$ri4s3Hp!~O%si4t5Hpos!#3F$ti4u7Hph!{B+ui4v5Hcov!s5%v!x~Ew!su$!sU%w!|h?!sU%x5!{$$!sU$x!sUC!wH$b!tREy6HwinL!s|%y!sVEz6Hhuff!sV%z!sVE{5Hlen!sU%!#;`=i4|6!vk%!sP$|i4}4Hcov!s4$!#;rCi4~4Hpos!sT$~!vhD504HcntpB0150!sTE15HwinU!sU$!LE@D52!sU$L!sU$!#>pCi535!vo$!sU$!#>,Ci544Hlen!sT$4!vm>557Hroot!#6h$55i565Hc!v}&56!uk+!#6w:576Hupper!sV$7!tfE85Hwork!sU$8!sUE9!{2$!s5$59!sUE:!y\$!xN$5:!sUE;6Hcode!sV%;!sVE<3Hn!vr%<!sSE=4Hmxz!sT$=!sTE>5Hmxn!sU%>!sUE?3H!wy&?!sSE@5Hmas!w:%@!sUEA5!y%$!sU$A!yR?B3Hph!sM$Bi5C5Hused!s5$C!t3ED5H!#Bp$015!'{^=i5E6Hinv2'pB215Ei5F5!s6$!s5$Fi5G5Hctx!s5%Gi5H3Hpf!s3$HpB213Oi5I3Hcp!s9$Ii5J2He!s2$Ji5K2Hd!s2$Ki5L2Hc!s2$Li5M2Hb!s2$!$BY$5i5N3Hb!{H%Ni5O!zQ$1!s5$O!u_EP3Hh!sS%P!sS?2!sS$Q!uS$!ub%Qi5R5Hstep!sd$Ri5S4Hs!@zF$5Si5T5Hlea!~o%Ti5U4Hinv!s4$Ui5V4Hct!y7%Vi5W3s!#8^$5Wi5X2s!xJ%Xi5Y4!|l+YpB013Ko").
Qed.

Lemma sub_step_break : forall c cnt0 st st1,
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> CtxLeafOk c -> SubSt c cnt0 st ->
  it_step c st = ItBreak st1 -> SubPD (it_finish st1) (x_root c).
Proof.
  ltac2:(KReplay.run1z (kr_t_CfgBitsTblLeaf ()) [] "#8ZQp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g0000g001PS10g002iS11Q11g004HS12f3f2O2g005^S13f4!s6$3g01S@f5O1g01TZf6f5f4O3g00<jS14g01V0g01WQf7f5O2g03C9f4O1!sI$:KS15Q15g00:fS16g00;BS17g00;`S18O1g007NS19f8O1O2Q16Q!s2%Q!sK$<ES1:Q!s%&8O1O1S1;O1S1<O1S1=O2O2Q15Q14g00=DS1>g00=bS1?f!t%%?AS1@g00?^S1A!sy%@;S1B!ss+CQ!tI,7!s<%2O3!sz$5!t[$!s;%g00@`S1D!tt-!s2$Q!tR+g00B>S1EQ14Q1>f7!sG&!sa$BWS1FO3O1!s{$>!sT%72S1GQ1Df9O1f0!s{$f0!sv$S1HO2!sn&9f1O1Q1FO3pB1000i201lpB1120!ss+!tv-f0O2S1IQ1HO2S1J!s@$F!sk%O2!sh%!sc-6Q1Fg00C5S1K!uP'!sz/F!su%LQ1Gf0Q1Kf9!v=$2!sc/DUS1Mf:f1O2S1N!v:&N!v6&!u&'11i!tE$!uw%4Q10f7g00F4S1OQ1M!vh%!tQ&!wD&4Q!za$GJS1P!x;&HiS1Q!sU:6g00J@S1Rg00KTS1SQ!s%Lg00L3S1T!y#%UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^!sZ%_O1S1`O1S1a!wO+7O3S1bQ1AQ1C!xD&c!y?'LRS1d!xO%Q1bQ1c!uj,>!yo+!zL&3!sN-!sr%7Q1BQ!{l%eO1S1fO2S1gO3!w`%!|N,!zk&!s$9!x1+Q19!xE%Q1G!s2&!t1'!s%8!|F&hO1S1iO1S1jO1S1kO1S1l!sA%mO1S1nO2O2f4!z\1Q19f:!~E-:!|O/!u^'?f;O1Q1@!ue'9f;!}UDQ1D!sL'6!s2&!t#/!}K':!sN'!|`%!}F-!us$Df<!}A'!}7,<!}72!}21!|p'<!|p>Q1K!tk'!t<+!|a,<!|a2Q1Mf=!|\%o!uF&o!|\0!|W3:Q!|R%!uj$!t8&!|R-Q1P!sA%Q!sK:6Q1RQ!zw-:O3S1pQ!zl&Q!zg,p!zg5;!zg7pQ!zL2;!wg-!s$9Q1>g00fZS1qg00g:S1r!~P$gfS1sQ!s3&hdS1tQ1>!v;%ug00i`S1vQ1>!sE$j>S1wg00jbS1x!s;'kMS1yg00klS1zQ1zg00lLS1{g016`S1|Q!sQ&Q1yQ!sG$Q1{g00llS1}!sB:mPS1~!u#$17DS20!uj$!zZ'S21g010GS22g00n;S23!sF$8O2S24O4g00oES25O7S26Q!t29Q!t,$Q24Q22Q!t-&=O2S27O4Q!sa%8O7S29g00oeS2:Q1zO1Q!uC9!t2B!t+%FO2S2;!t=$4!t2+<!tmCg00n^S2=!sl'nO2!sc&O7O8g011R!sf,{O2S2>g0124S2?f0f2g012fS2@g00YmS2Ag013@S2BO2S2CQ14Q!s9%`f0f2O2Q2BO3dg014L!u%%f1O3S2DO4S2Ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB012!}~+!#;9&!x4$FQ1Gf1!uJ%!}-/5f0Q19f=O1f2O2i267__arith!t$$6i272_H!s~$7i282Hr!s2$8f1f0O2n20110!s#$12!s/&!~V-!#?n'G!#7i'!tM$g03DZf9f7f6f0f1O!#5R$4g01aaS2Gg00\]S2Hf6O1g03F;S2Ig00S<S2Jg00S\S2Kg01i[S2L!#@],_ZS2Mf7!t@$!s?,Q1@g008mS2Nf7!sN$^;S2O!sN%O2S2PO2O1Q2H!sD&N=S2Qg00a9S2R!s:%3G[S2Sg00T9S2Tf7O1Q!sg,Q2Pg03H;S2Uf9f7O2O5!#3Y-2T!u<%1^dS2VQ!se'N!se&!sP/Nf6!sA,!s?/O!s?%O!s?'!s<%R!s<%!tr$!#4K$O!#9m+2G!uH&Q2IQ2JQ2K!v1/2M!w_&!vE0Q2N!wj$2O!#<U&S2W!v;'!s?$QQ2R!s0%SQ2T!sS2Q2WQ2Uf:f8!uz6!tX$V!s[+Nf8!uu67!sA,!uu17!t7,!uu-!s<$!t^$!uu'g03I[S2Xg03K1S2Y!z1%!#<]%f0!v7,9!v7=:!v79:!tQ%:!v7'Z!v7':!v7+:!v7+!sS1Q2ZQ2Uf<f:!v76:!v7+;!ut%;!v76:!sA,!v71!t7&;!v71!s<$R!s<%!y+0!tA%;!tA+<!s~%<!tA6;!sA,!tA1!s?$O!s?'!tA'!s<$R!s<%!uj%XQ2Y!t/$19f?!wF,!tQ%=!tQ+>!t6%>!tQ6!sA&?!tQ4!s?$O!s?'!tQ'!s<$R!s<%!uj2!sk$Q2Nf@!sr4!s?$O!s?'!sr'!s<$R!s<%!uC+@!uC%C!uC1NfA!t&%B!t&4B!t&%C!t&1!s<$R!s<%!tt0!sP$Q2OfD!sW1!s<$R!s<&!tY%D!tY%G!tY1OfE!sg%F!sg1F!sg%GO1O3f=Q!{l+GO1g01c:S2[fJfHO2O3g03LSfKfIfHfCO4!tl+g01`HS2\g00XMS2]fI!uk%I!|/&]fI!s5&!#FV-!s9'4Q1F!t_,!s\&DfK!uy4\Q2]fJ!t%%J!t%+J!s5&!t%3J!t%6!s\$DfL!vK-!s9$9fM!vK1!t9$L!t9%L!t9+L!s5&!t93L!t96M!t9%OO1O3g01k\fPfOfNfLfKfIO6Q1>!#G9$2R!sJ$2!#;$$m9S2^Q2[fRfPf!ts$H!s/$2!#Rn+91jpB1129g01nTfQ!s~$MfLfJO6g0201S2_Q19fQ!xF%OO1Q2[fQfOO2g00LlS2`!#G$1PO3fOO2O4g021JfR!sz$NfMfLO6Q16Q2NfP!vD%R!tx%!#IJ0!#K}&T!#5#$O2g022gS2aQ19fUO1f!#5Y$!tD3TO3fSO2!sf'@Q1=Q2NfS!sl'S2bO3Q1EQ!so%VO1f2!sl5UO3fTO2S2cO3O1g024?S2dQ2[fWfUf3O3O1!#@]'!s+/12!s>&g029bfS!ul$OfNO!#M1$9fS!xk%Q!uh?U!tz'!tr-!uc%c!uM3!v;+!uJ/W!uJ9VO3fUO2S2e!#Nr'4Q1>f3g00P1S2ffV!}y/!vz6WO3fV!vz5V!t~,Qg00NZS2gQ19fXO1Q!s|&!sZ1!sB%!u/'!#DH,!vi;;?fT!vk$!zS$O6!vk&T!vk%!yU&!u,%b!u0$g!vf&Q2f!xi%!tN3!w&+O3g02<aS2h!w1&!#<G%TO1!sZ&2M!w,'Q2[fVfTO2Q2f!s:$4!u&/fQQ12fUfTO2fQQ13fV!s3$3Q15Q!|J%W!|J%!tf$H!s,%e!#5F,!tH&U!tH/!tv&g01dOS2i!s6$3Q1d!s[$!|R$!sU$!t&$!u{,i!sk-!sB'S2j!#5O'G!t\+!sf$!#5e,g02A5S2k!to$Q2f!sE%S2lO1!t]'3!sS/BNS2mQ!sE%R!sE-6!#@m-!t1,6!uZ$M!u'0S2nQ1D!u7'5g0273S2o!sM&g028MS2p!vP+R!ta'qg00QOS2rQ1@Q2e!xc&!uL$!u,+sO2Q2jO2S2t!tg$g00[GS2u!tR'2qQ!s@&!u%$@!tm$s!yC3W!yC'Q2eO2g02ChS2vQ2nQ2]!wh'!uR$!w>%2QQ2jQ2r!{u%QlS2wQ2J!so'!tm,!#8<,!t?,!v#$!tC0!s$;!#9`%!vi&!|_$fP!z$&Y!vH%!v'$H!s,%!~'3XO3fWO2!z>5X!z>/!}^&Q2i!s1$!z91!sP$9fZ!z91X!z9/!sB$S2x!z91Z!z9%X!z90Q!z4%XQ2f!s@%S2y!yV%X!#@t1mQ!s@%R!s@-!z/0X!z/4!ty/S2zQ1D!u,'5Q!z&%XO1Q!y}%X!t&,2S2{Q!yx&!v_3YO3fXO2S2|!z9&!uL$!u2+}O2Q2xO2S2~!~b&u!t5+{Q!s;'!z4,}!z43Z!z4,|O2Q2vQ2zQ2]!wY+!z/%X!z/&x!z/%Q!z&+Z!z&'X!z&>Z!v5-!s$?!y:3Y!y:/Y!y:,Y!y:4!sP$9f[!y:1Y!y:/!sB$S30!y:1[!y:%Y!y:7YQ2f!s@%S3!u\$M!tH'!y:-!s@%R!s@-!y:0Y!y:4!ty/S32Q1D!u,'!y:'Y!y:+Y!t&,2S33!y:;ZO3fYO2S34!y:&!uL$!u2+5O2Q30O2S36!y:/YO1Q33Q!s;'!y:+35!y:3[!y:+34!y:%32Q2]!wY+!y:%!t{$QQ30!y:3[!y:'Y!y:>[!v5-!s$=!#4<%!vb&\O!#Fv/!yJ$[!yJ/[!yJ,[!yJ4\!sk%^!yJ1\!yJ/!sB$S37!yJ1^!yJ%\!yJ7\Q2f!s@%S3!xq&\!yJ5!s@$R!s@-!yJ0\!yJ4!ty/S39Q1D!u,'!yJ'\!yJ+\!t&,2S3:!yJ;]O3f\O2S3;!yJ&!uL$!u2+<O2Q37O2S3=!yJ/\O1Q3:Q!s;'!yJ,<!yJ3^!yJ,;!yJ&9Q2]!t-%!yJ+\!yJ&7!yJ3^!yJ'\!yJ>^!v5-!s$=!tw$!w&019f_!ss%6!s2&!#o@6!s=$!#o@,_!tX1!ux&!t#1D!t#-D!t#3!#o@&^!sN'!#o@:`!#o@4`!#o@G`!#o@A_!yp+!#o@2`!w]'!sT+Mfaf!xy$>!uF%3>!#o@?^!#o@%!uj$!t8&!{],0Q1P!sA%Q!sK:!#o@2^O3S3?!#o@4!s:%!|^-!w-'!w^&3!sN-!#o@0_!wg-!y@:!#3d$]!y9%!v1$f[!xQ39fa!yR-a!yR9b!yR2b!yRHb!yR-b!yR9a!sN'!yR;c!yR5c!yRHc!yRBb!yR<c!yR6d!yR%@!yR&@!yR@a!yR&!uj$!t8&!yR2b!yR+!sK6!yR3aO3S3A!yR6A!yR5b!yR7A!yR3b!wg-!yR:!xm/c!xm2c!xmHc!xm-c!xm9b!sN'!xm;d!xm5d!xmHd!xmBc!xm<d!xm6e!xm%B!xm&B!xm@b!xm&!uj$!ye'!xm1c!xm+!sK6!xm3bO3S3C!xm6C!xm5c!xm7C!xm3c!wg-!xk8!#3?$!~k$9!v/%!#?}'1?fe!x}2e!x}Hf!x}-f!x}9e!sN'!x};g!x}5g!x}Hg!x}Bf!x}<g!x}6h!x}%D!x}&D!x}@e!x}&!uj$!t8&!x}2f!x}+!sK6!x}3eO3S3E!x}6E!x}5f!x}7E!x}3f!wg-!x}8!x=7g!x=-g!x=9f!sN'!x=;h!x=5h!x=Hh!x=Bg!x=<h!x=6i!x=%F!x=&F!x=@f!x=&!uj$!y5'!x=1g!x=+!sK6!x=3fO3S3G!x=6G!x=5g!x=7G!x=3g!wg-!x;6!~:%!}z$9!v,%f0!xM5i!xM-i!xM9iQ1Dfj!xM>k!xM5k!xMHk!xMBj!xM<k!xM6l!xM%H!xM&H!xM@i!xM&j!x$%j!xM6j!xM+!sK6!xM3iO3S3I!xM6I!xM5j!xM7I!xM3!sL$!w?%!}b;!wh'j!wL&!wh<l!wh5l!whHl!whBk!wh<l!wh6m!wh%J!wh&J!wh@j!wh&k!wC%k!wh6k!wh+!sK6!wh3jO3S3K!wh6K!wh5k!wh7K!wh3!sL$D!zJ'O!}57!|a$9!v'%f0!wx,lQ1Dfm!wx>o!wx5o!wxHo!wxBn!wx<o!wx6p!wx%L!wx&L!wx@m!wx&n!wS%n!wx6n!wx+!sK6!wx3mO3S3M!wx6M!wx5n!wx7M!wx3!sL$D!tC&!|`7!wH-p!wH5p!wHHp!wHBo!wH<p!wH6q!wH%!$K|%3N!wH@n!wH&o!v{%o!wH6o!wH+!sK6!wH3nO3S3O!wH6O!wH5o!wH7O!wH3!sL$D!z&'O!|@5m!|@%p!|@'!wX-r!wX5r!wXHs!wXBr!wX<s!wX6t!wX%P!wX&P!wX@q!wX&r!w3%r!wX6r!wX+!sK6!wX3qO3S3Q!wX6Q!wX5r!wX7Q!wX3!sL$D!tC&!{x8!ve't!veBs!ve<t!ve6u!ve%R!ve&R!ve@r!ve&s!v@%s!ve6s!ve+!sK6!ve3rO3S3S!ve6S!ve5s!ve7S!ve3!sL$D!yG'O!{=3q!{=%t!{=-!vu'v!vuBv!vu<w!vu6x!vu%T!vu&T!vu@u!vu&v!vP%v!vu6v!vu+!sK6!vu3uO3S3U!vu6U!vu5v!vu7U!vu3!sL$D!tC&!zZ3!v@'w!v@<x!v@6y!v@%V!v@&V!v@@v!v@&w!us%w!v@6w!v@+!sK6!v@3vO3S3W!v@6W!v@5w!v@7W!v@3!sL$D!xz'O!z51u!z5%x!z5'!vP'y!vP<{!vP6|!vP%X!vP&X!vP@y!vP&z!v'%z!vP6z!vP+!sK6!vP3yO3S3Y!vP6Y!vP5z!vP7Y!vP3!sL$D!tC&!yh1!v+3|!v+6}!v+%Z!v+&Z!v+@z!v+&{!u_%{!v+6{!v++!sK6!v+3zO3S3[!v+6[!v+5{!v+7[!v+3!sL$D!xf'!yT0y!yT%|O!#<z/!v<,~!v<5p+01@!v?%\!v?&\!v?@}!v?&~!ur%~!v?6~!v?+!sK6!v?3}O3S3]!v?6]!v?5~!v?7]!v?3!sL$D!uc'!yC-!u6$~!u6%!un$!tl$!s0&!u<3!sG+Q!sT@!uE3~O3S3^!uE6^!uE4!s{+!uH3^!uH2!sO+D!tL,!xe/}!xe$p+01AO!#aI+0!s7$!ud,B!u6+B!ud9C!ud/C!sT+C!ud=!ss%3S3_!ug6_!ug8C!ug7_!ug6C!ug+C!ug-!u%2D!u%/D!u%+D!u%ACO3S3`!u%6`!u%8D!u%7`!u%6D!u%+D!u%'!wh%!wE+!sM$E!wk/!u?&F!u?/F!u?+F!u?AFO3S3a!u?6a!u?8G!u?7a!u?6G!u?+G!u?+!tQ:GO3S3b!tQ6b!tQ8H!tQ7b!tQ6H!tQ+H!#4c%!vh+F!vh+IO!#;m+!tg3IO3!td5!sL4JO3S3c!ty8K!ty7c!ty6K!ty+KO!#6^+!tA<KO3S3d!tA8L!tA7d!tA6L!tA+!$M@$!v:+J!v:+!$N''!tW<MO3S3e!tW8N!tW7e!tW6O!tW+!$Mw%!#h`22N!sv&!s\%!s5+!#c?-!#:+&2T!sR-G!s5,!$07&!sq,!zP,g00UXS3f!tQ$!sI/S3gg00VoS3h!s|-5Q1GQ!s8+Q2QQ3g!sa3!x2,!#Ik$!ut$2]p+01Pf!w4$A!$mr$ZMS3if!uZ'P!t0%F!sE,jS3j!sE3!$-E$!t}$Q!s@/!s731O2!tv&!sE,f1O1n01!$fc$20000!s41!#S[5!u2%`!xk5OO3!uf%2S3kQ2r!$/9%!u|-!wU1!$0D,!wN2!yT%2u!y$&PO1Q2H!sH&Q3kO!$4|'!tZ%O!sA'1F!z6/2M!s>+!sm'!sE0R!s]:f!s>+7Q!%'\+!s%n<!wS$!s$XS3lO3!{\2!uS+!#@%3!v:0!uz2G!v{/!|`/!|I%!#x?%!t%+S3m!vP,!t00!vM'g00bXS3n!|s-3m!#9a-!y@%g00c8S3o!x@'!sg,O2O1S3p!~4%3p!uO7!s$3!#4T+!uY,Q!{C'KQ!#3>6!|C&6!s5,!#3><!$VD%G!s5,!#3>/QO!#:h0!}:%R!sD/S3q!}&&QO!#342Q!#34%q!s\3!#34=S!#34+Q!#3/,!$T1%!#3/%Q!#3&,!s@&!#3&,T!s@/!s73!#3&+!sE,!#3&nR!#3&$QO2S3r!#3&2!ur$!wA1!#3&3!w:+!#3&1S!#3&'QO1Q3r!#3&7Q!#3&9Q!yS+S!#3&6Q!#3&9!t8$!}F0!so1!ze,!tV7!t>2G!u?/!ua,Q!}F5!t%$S3s!tl,!}F5!ti$n!zv-3s!}A5Q!}<+Q!s],!}<%t!}<&t!uE7!s$3!|H6!$[y%G!s5,!|H0RO!|H7S!sD/S3u!zH&RO!|H3R!|H&u!s\3!|H>T!|H9TO!|H;!s@&!|H-U!s@/!s73!|H,!sE,!|HoS!|H%RO2S3v!|H3R!|H-!vM&!|H4!w:+!|H2T!|H+RO1Q3v!|H8R!|H:R!{0+T!|H7R!|H:R!|H4!so1!yq1!tV3!t>2G!u?/!ua,!|H6!t%$S3w!tl,!|H5R!|H/!s3$w!|H?R!s],!|H%x!|H&x!uE7!s$1!#:\+!uM,UO!$'+/!|^'!zK&G!s5,!|^0!t3+!|^0V!sD&!$`:$3y!z^&!$ad+G!s8,!{L$y!s\3!|^>W!|^9!$bD%!|^6!s@&!|^-X!s@/!s73!|^,!sE,!|^oV!|^%UO2S3z!|^3U!|^-!vM&!|^4UO!|^9W!|^+UO1Q3z!|^8U!|^:U!xw+W!|^7U!|^:U!|^4!so1!|^<!t>7G!u?/!ua,!|^6!$h,$3{!tl,!|^5U!|^/!s3${!|^?U!s],!|^%|!|^&|!uE7!s$1!{c0W!u2&V!tr%}!yc&V!{c4!$nQ%3}!s\3!{c>X!{c9X!{c<X!{c4Y!s@/S3~!s:3!{f,X!{f'Y!{foW!{f%VO2S40!{f3V!{f-V!{f:V!{f:X!{f+VO1Q40!{f8V!{f:V!zN+X!{f7V!{f:V!{f4!so1!{f<!t>7G!u?/!ua,!{f6!x&%41!tl,!{f5V!{f/!v0$1!{f?V!s],!{f$4!u'$6Q42!uE7!s$/!#9D+!uK,YO!#]d'3~!ye/!{h0!$cE&!tG$Z!uj&Y!z4'!s7/!{y>[!{y9!$f_%!{y6!s@&!{y-\!s@/!s73!{v,!sE,!{voZ!{v%YO2S43!{v3Y!{v-!$fI%!{v4YO!{v9[!{v+YO1Q43!{v8Y!{v:Y!x9+[!{v7Y!{v:Y!{v4!so1!{v<!t>7G!u?/!ua,!{v6!$lH$44!tl,!{v5Y!{v/!v0$4!{v?Y!s],!{v%5!{v&5!uE7!s$/!{I0Z!{I/[!u=&Z!y_'!s7/!{I>\!{I9\!{I<\!{I4]!s@/!s73!v[$6!u$&!sH,!{Lo[!{L%ZO2S47!{L3Z!{L-Z!{L:Z!{L:\!{L+ZO1Q47!{L8Z!{L:Z!z4+\!{L7Z!{L:Z!{L4!so1!{L<!t>7G!u?/!ua,!{L6!$m>$48!tl,!{L5Z!{L/!v0$8!{L?Z!s],!{L%9!{L&9!uE7!uO-!#8B'!uI,]O!#8B%G!y`,Q46!{;;_!{;9_!{;<_!{;4`!s@/!s73!#7^+!sE,!{8o^!{8%]O2S4:!{83]!{8-]!{8:]!{8:_!{8+]O1Q4:!{88]!{8:]!wU+_!{87]!{8:]!{84!so1!{8<!t>7G!u?/!ua,!{86!t%$S4;!tl,!{85]!{8/!v0$;!{8?]!s],!{8%<!{8&<!uE7!uO2!zc4`!zc9`!zc<`!zc4a!s@/!s73!zc,!sE,!zco_!zc%^O2S4=!zc3^!zc-^!zc:^!zc:`!zc+^O1Q4=!zc8^!zc:^!yK+`!zc7^!zc:^!zc4!so1!zc<!t>7G!u?/!ua,!zc6!t%$S4!tl-!zc5^!zc/!v0$>!zc?^!s],!zc%?!zc&?!uE7!uM+!#6s'!uG,aO!$Bs/!zy-b!zy9b!zy<b!zy4c!s@/!s73!zy,!sE,!zyob!zy%aO2S4@!zy3a!zy-a!zy:a!zy:c!zy+aO1Q4@!zy8a!zy:a!w@+c!zy7a!zy:a!zy4!so1!zy<!t>7G!u?/!ua,!zy6!t%$S4A!tl,!zy5a!zy/!v0$A!zy?a!s],!zy%!$sw%4B!uE7!uM6!xY6c!xY%bO2S4C!xY3b!xY-b!xY:b!xY:d!xY+bO1Q4C!xY8b!xY:b!wA+d!xY7b!xY:b!xY4!so1!xY<!t>7G!u?/!}\/!xY4!t%$S4D!tl,!xY5b!xY/!v0$D!xY?b!s],!xY%E!xY&E!uE7!uK&!#4R'!uE,eO!$wC-!xo7e!xo%dO2!xl3d!xl-d!xl:d!xl:g!xl+eO1!tF8f!tF%e!sa%!y04e!y0:e!uQ+g!y07e!y0:e!y04!so1!y0<!t>7G!u[/!ss'!y08!t%$S4F!tl,!y05e!y0/eO1Q4F!y0?e!s],!y0%G!y0&G!uE7!uK,!wa+h!wa+f!wa:g!wa%f!wa:f!wa:f!vI+h!wa7f!wa:f!wa4!so1!wa<!t>7G!u[/!ss'!wa8!t%$S4H!tl,!wa5f!wa/fO1Q4H!wa?f!s],!wa%I!wa&I!uE7O!}i0!uC,i!}i&!ww+j!ww+h!ww:i!ww%h!ww:i!ww:i!tB+k!ww7i!ww:i!ww4!so1!ww<!t>7G!s8,!ss,!ww8!t%$S4J!tl,!ww5i!ww/iO1Q4J!ww?i!s],!ww%K!ww&K!uE7!ww%\!#Cj%j!u#+jO!%g[%!s3$!s;,O!%-s1!#DX%g02ISS4L!#D''mO1O2g02J5S4M!uE%!sB03!#DX-!sS$O2Q3jf2!s9&!$qQ$2AQ!sd+3!s@&o!w,%!v?%A!s~%!tx'2!sx&21!tx1!sD'f5O2S4N!#Ds0!x~$f1!t5&4!sh&0O1O3S4Og01<;S4P!t=$!t&'Q!#GE-!tK+!tp&23!xC%Q!tN,S4R!t4$i2:2H!&=e$:pB0!$cd,!x4&!u406!t?/=O!%`+$:2S4SQ2AQ3!w\&22!s^+2!vS'!v</0Q4RQ4Q!uj6i2;1b!tU$;p!#t`$Bg02I1S4T!sw-1O6!u_32!t>0!w+,!vg$0i2<4Hh!&'C%<!t-$:f5f0f4O7i2=1e!s9$=f0O1Q1EQ4OO1Q!v~&!#J{&5!v#/S4U!#J~/!sC0!#J~-!tf+!s@$!s731!#J~&!sE-f5!#J~@!ul$!y,$!vP%S4Vi2>1z!u8$>g02JX!t]1g02K:S4WQ1G!tv3!x<-f5O2Q4UO3Q3if6!x'3!sd%7!yc/!sd,3O1f7O2!{f3!v=-9!sP&5!vZ%X!v@06!sC/!s73!v@,!sE,f9!v@C!|K&Gf8!sq&4!u?%@!v[$FO2i2?2H!&13$?!xc%6!sP,f8O2Q4L!u+1!~S,!s=/3Q4X!#3'$:!s<&6O!#3'2;!s@&7!#3'9!u~'!sh'9!u_'!s7/!u~,!sE$S4Y!sH$f=!v%3!#3@0<!si&8!#3@$Zg00dSS4[!tU&4Y!sU%8f0O1O2i2@2H2!v4$@!{q+ZO1fxf=g00e2S4\Q!$/>&!tW']Q1GQ1FQ1CO2S4^Q1!$0$$!sI$!&BG%!sF%A!sa,;!sa%_!$bS,000S4`!sd&!sr%ag00eZS4bg00f6S4c!sg,<O1f1O3pB0000i2A2Ha!u,$AS4dQ4aQ4b!sp'A!s[0O2S4e!$cq/AS4fQ!uM&M!tj-gQ!uB,M!sd+!uB1!s>$=O1O2!u?3h!tS&!u&&!sO$>!u&/!t|'i!t|7!sU'O2S4j!t|3k!t|&1=O2S4l!tu,1=!tn,c!t_3m!t_01=!tX5n!tX1c!tF3o!tF'fO2S4p!tF-!s7$q!tI'gO2S4r!tL1s!tL1f!tL5t!tL1g!tL3u!tL'!#M&+2A!v@%vO2S4w!t^-!sI-B!sI%x!x$2!sI/C!sI%yO2S4z!vU3{!u/1!s]-D!s]%|!uA5}!xA64|!y:0!sN$~!uI-Dp+02E!#C=&2E!t'$50O2S51!uP1!sP$!$^Q'2F!sP%2!uW6!sP$G!sP+G!sP%3O2S54!u^255!u^4!sd$H!sd+H!sd%6!ue457!ue656!ue458!ue'!t\/9!uS-!t6,!uA1!s>$I!sV%:!u/3;!u/1!sR$J!|w65<!tu6!sU+O2S5=!u#3>!z10!tU0?O2S5@!z13!su0A!z18!sI%K!sI%B!#3>35C!z-6!sZ%L!sZ%D!uP5E!wG7DO2S5F!uI3Gp-0!s%AQ1>!s%/g01K4S5HQ1rg01KTS5Ig01L@S5J!sD%MRS5K!sR$]O2S5LQ!s?'N;S5M!s1&d!s-%OE!#EQ&5NQ!s\&[O2O3S5O!s6'TO2S5PO3O3g01OcS5QO2Q!tN$Q5I!t'%!sQ'^O2S5R!s:'M!s+$!s~+\O2S5SO3S5TQ!sv%Q!sq$1qQ1rO1!s7$!&O=,FS5U!s^$tQ1>f2O2S5Vf1Q!s;%!sA/4O2S5Wf5g00iBS5XQ1>O1O4S5Yf3!sU65O2S5Zf5Q!sP-[!s51\O4O4Q!&PR%Q1w!&OY82K^S5]!&MtU!&Ob$B!w@+^g01:NS5_!sA':Q1hO1S5`O2S5a!&MT&6S5bQ!&O='w!tGU5aQ22Q5^!&O2&5c!suC!t?F!&S2910nS5d!sB7f!u@$e!tyB^Q22Q!&R9+5fO7!urc5_!&Q~+!srBg02GIS5g!uiN!wAG!xM,!xh&h!uV+iQ!vL:8O6S5jO7!tEYhQ2=Q!yY+S5k!sm;!tL:9O6S5l!s[R:O6S5m!&VxX1!vF05`O1S5nO2S5o!u:+p!tF;;O6S5qO7!s$'!{DD!xNP!tC:<O6S5r!s[R=O6S5s!s[R>O6S5t!s[R?O6S5uQ5i!v3+!sfQ@O6S5v!s[<k!s^;AO6S5w!wNI!y?]!{@+!}4H!#3T&O7S5x!#3T`h!&^T/!uW~h!uWIh!uW4yQ!&a8_4Q2=!#8y+Q5fO7O8!s$5Q2>Q2E!&_G$!&_;$!&_2$pB0125i2B4__x!#Qu$Bi2C4__x3!s4$Ci2D4__x!sP%Di2E4__x5!s4$Ei2F4__p!#Uc$Fi2G4__p!sl%Gi2H4__p!sl%Hi2I4__p!sl%Ii2J4__p!sl%Ji2K4__p6!s4$Ki2L4__p7!s4$Li2M4__p8!s4$Mi2N4__p9!s4$Ni2O5__p1!#CT$Oi2P!s5$!t\%P!#C5R!#c[&f!#Av$4kS5z!#D0$Q16f4!#@g${!#cC&f5O3Q!sG,5f8!sL$!$q%'!sL$7f4!#ib+6f8f7O2f;O!#g8$Gf7f8!s2$f<Q15f=!#aq0f9O2S5|f>!#fV,!sp$f@Q15fAQ15fBQ15fCQ16f9f8!sN/5fD!t2&8f9O2fE!s?+!t0/:O2Q16f:!u'+6!&]f$!sM2!u#$6f;!#S<$5}!u6+:!sA$5}!#HW0!s+V125!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!$bR+!#K~,!#J0%~!#kn$!#K>$!#kn12J!#kn,!s3$5~!#kn=2J!s],O2S60O1S6!#`y%61!tE/!s$%S6!#a''O!t/'!sK,3S63!t[5lO3S64!s>'!u0'!#cP$6!#pE/!su56!t<5!s]$7!uF&2Q!s`82S68!#R/%!&V#%!&3e%!sQ'2p!uv'O1!vl/S69!&3n9p+02KO3!sP%2S6:!&3t$!t1&!vd1!yw$~O2S6<!w@%2u!tJ-69Q!s>'1!&3}&6;Q5FO2Q6:O2Q2vQ68!#i[%!sx$!wV%2i!u#+QQ5~!&3o1!ub'1S6=!t\/!#j7-!#V#0L!vQ3>O2S6?O!#qL/S6@!wI'mQ60!vL03S6!#lS'k!sC&M!sC-B!sC'!u/+5~O3S6C!}^/NO2!w^/Np!x;3fN!t~,fAfEfIfMp+01lp+01]fPfif!s1$ZOJ!&ou&Q8__sat257!s8$Qi2R!s8'8!s8$Ri2S!s8'9!s8$Si2T!s8&60!s8$Ti2U!s8'1!s8$Ui2V!s8'!#:,$Vi2W!s8'!#:9$Wi2X!s8'4!s8$Xi2Y!s8'5!s8$Yi2Z!s8'6!s8$Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8&7!u&%^i2_!s8'!u&%_i2`!s8'!u&%`O!#fn,i2a1ri2b1nn10212;12a00021012=1112b!sZ$;!s+$!#eG$?f0O1n20!sU$!#hU%1000!&sl$i2c2b!t[%c!sa%Q4Nf@f5f4O2O6i2d3Hn!#q2$d!so$!tE11!tE7!#:6%2!%aP'S6D!si%!#tm'>Q1JQ6D!#7B,0g03N3!}w-f!#v-$5Q1I!%L]$2!#uq'g01@]S6EQ!$;d+f2f1Q!#ir,!#xY%!#id01!%fw%!#id30!|_%F!#9Z0!#gH0!sO$1!#]O4!#iC;!#t5$6G!#[%0!#i@/0!ts2M!s^-H!#i@52!sA%I!tv?!sO$3!tvI!sR'O2S6J!tv3lQ4mQ4nQ4oQ4pQ4sQ4tQ!#fd76!sg%K!uA/!sF/7!sF%LO!#fa<!#R_$6MO2S6N!uT>!sZ/!#oD$6O!u_F6OO2S6P!wP8!#6^':!#4t':!t$%Q!uG3!sM$;!sM+!#nF$6RO!#fX9<!sP+!#o>$6SO2S6T!uUB!sa$=!sa+=!sa%U!u\GUO2S6V!u\9!tV,!#fO2=O!#fO8!#oE$6W!t~?!sO$?!z'H!sR+O2S6X!wQ<=!tL1Y!yk5!so0ZO!#fC<@!sI%[O2S6\!ykD!sZ%!#np$6]!w5G]O2S6^!u@1!#I}E!#cf$!#cb&!#bq&!#cS83O2S6_f3!#bm+!s2/O4S6`!#bwA!#OV:!'2wF!'1''7Q1jO1S6a!'13,!#YEqc!#V9:5O6O7S6b!#^0X^!#^006!t5<6O6S6dO7O7S6e!uRre!s@<j!s@<!#_L<mQ5c!#Z]Cq!s@;6cQ5r!sc%S6f!u_+29!#TpF!s+$B!s+$C!s+$F!s+$G!s+$!'4@$I!s+$J!s+$K!s+$L!s+$M!|$F!#>&+!z$$2!#R3+3f2O2f4O2S6g!#O~%2f3O2f5!#Fs$h!#Ql%7!#S'%5f9Q15f:!#S[$!|T$iO!#Qo,;!sk&3!sz%jf<!#Ge&k!#QN13!#QN$3!%dq2!s+/!#Ph6!#P\M!#PJ7!#47%l!#I6%?O!#PJ5?!#PJ-?O1Q6l!#PJ>?!s],O2S6mO1S6n!#PJ%n!tE/!vF'!#O1,?O1!sH-3!tU5l!s;,!u#'!$A%%!#P>,!sl:O!sW15!#Kk,m!#Kk'!'-22m!sC&R!sC1!$:t,M!vW1!#Q4,!tV12S6o!#<f%AO!#Q42?!#Q4-?!t?02S6p!#Q4=@!#Q4$?O2S6q!#Q4+A!#Q4'!sj&rO2!x#$S6s!#Q41!xA$pQ!s>'1!#Q4'rQ6^O2Q6q!#Q4%o!#Q4%!sx$!#Q4-!u#$QQ6l!#Q45A!$QK$!tY,!#Q1<A!vN3tO!#Q+/O2S6u!yL1!tM+6lO!$@1&!w=0fBfAp+01RfEO>pB212!#Mr$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`O2i2e2HipB012!#KX$1O!#X8&!x-0f!ye$FO3Q4S!sC$@!$JI4nO3S6v!s>1!$FS+mO!$E>,Q!$FS'm!s;,!w7/O3O3S6wO!'%k$4!$>:%!t@3oO3S6xO!#cs$>!$@M%1F!sZ+Q1@Q6xf0O2Q!sM-1qg02aMS6yg02amS6z!#8d$!s-&O2S6{O1Q1sQ!s-$5HQ1>Q6xQ1q!sF%!#|u$>O1g02bWg02cFS6|f0f1g03;h!&{o$eI!tN$8O2S6}g02ja!tj%O2O3S6~Q!s;$f3S70Q!'HF+2fO!u8'!v]'Q!|_%g02g@S71Q3jg02g]S72f1O:!ts$yQ6y!tC%h>O2g02hf!u?&!tq$iNQ1>!s^%j4S73!t0:Q!t'$Q72Q6|f0Q6~O<Q!sSL}O<O4i2f3lm!'Is$f!'JX$O7i2g7fv_lis!$E`$gi2h8hyp!s8,h!wr-v!v@$Q6vO3eQ6wf0O6Q2Q!sA'!yo1!yl'O3O!$\,6!$L<%S74O2g03OOQ6v!zI8!#S'-!zD%!#S'1!&?F%!#S'2!#SC$!#S$C0!#J'A6F!#Rn<!#TN%!#Rn10!t^5!#S-+!#RhC2!t^CI!#RV[5!#6l%!t~+6K!tw26L!wZ%5!ts<6M!tlAN!#Qj@9!#6P'!#Rl$76!t^0Q!t^3R!vP@6S!t[AT!#Pi=;O!#Pi5!$B04!s>%!#R3$77!#PiC>!x+CW!#PWC!t:&8!v70Y!v73ZO2S79!v:?[!tWA\!tW21!#OP41u!#NjB29!#H_/Q2>Q!'Wm$Q2CQ2DO4S7:pB!#Hj8!t@$J!#F<1!uq$;Q16f!$T{$S7<!tv05f0!{3&>O1f]O!s~%!#<w~!#<w$4!$U5'2QQ2`Q6v!#4=$2Q74!#5g%S7=eQ7=!#Iz'!#4L+!xG&!~v&!#?U+!sB%!y}-!#`e$7>O!&|4-!s?&!#5C0!#EI,!$]f$n!$]f%!sF$S7?!#D~&!s7$!#E]07!#DD'!sC-!#E]1!t6-!#E]+!uB3S7!~5'!uQ&!#E]+!sQ$!#E]&!s3%R!tm-A!#E]+6x!s>%2S7B!#EK+0!#Cp&!sX'CO2Q7>O2S7D!#EK0!t'$7AQ!s>'!#EK'7C!#YY5!tw$O2O2Q7B!#Eb$7!#@x&!&Na%Q!#Eb&!u+%QQ7>!#Eb50!#Eb+!vI'!#Eb:0!vS1!s$;!#99-!#9N$p!&/d$!yb-o!sq+1!yb4o!yb2!#el$7E!yb+6!#;7+!sI&2!sk3!sB%!sk-!#f>$7FO3Q6H!%J7$!sk%2!sk+4!sk43!sk2!$YY$7GO!$ho524O!$ho7!s>%!se$6O!$ho4!s]7f!s>'!$ho/!so2!w5-!tV6!t>2G!s8,!ss,!vl+!uY/!#gx$7H!tl,O2!ti8!#R[&4O1Q7!$mh>24!s],O2S7IO1S7!&]]%7J!uH7!yY1!w<'Kf:!ua35!w9:5!uy+7!w975!w9:5!w94!so1!w9<6!tV:6!se+8!tV76!tV:6!tV4!so12S7L!vF6!#l[$7M!${p+O!sX&!tk8!#@O+;!tk79!tk:9!tk4!so1!vA5!t<$!#lQ+<!t<7:!t<::!t<4!so1!u|5!#m1$7N!u|,Mp!#m$/>O1O3S7O!tQ3=!tQ:=!tQ4!#m9+!#UL%O2S7P!#IU-!#jb%7Q!#IX1!#UD&!#u]3!#jO$7R!#A=0S7S!#I^5A!$T157T!#jE5!sU+O!$V/27U!#uc/!tL&V!#Iv2AO!#Iv8!$[@$7!#n^1S7X!#I|5C!t|7Y!t|7!sU'!t|5Z!#J9M!$ZS$7[O2S7\!#ul8!$Xn$7]O!#ul<!$Z1$7^O2S7!$dx27`!#GU0!s]-!$Wi$7a!uh5b!uh67a!ua5c!#IQ/!$/L$7d!#IT2K!w_-5~!tn3e!#IE5M!wM7f!tc6!sU+O2S7!$aa27h!tm&5DO2S7i!#s#8!sc&jO!#s#<!&8e$7kO!$ZD27l!v{6!sZ%O!sZ%m!u>5n!v{7m!v{5oQ1!$=f,!$XH2!$X41XO2S7pO3!$Xg0UO2S7qQ5PO3S7r!$XH3!#sbB5W!#sL-S7sf4!#s[-!#sXC!$RxE!$QQ'!+1C'7tO2S7u!#q@&7v!#psCc!$G{_24Q5_!$EJ,!t<Cx!$HE}!$Xr'7wQ5fO7S7!t<,2<!$F~J!s+$!#q4-D!y`014!$Cz$2O3Q!$D1'2f3O!#AJ1f6O2S7yQ16f6!#o<%S7z!sJ2!%`v$f5!sG+{!{>%f5O2S7|!|</!s+8!$Ac7!#P{'!'km$!|]&!|g,!#6|%M!#ct%fJf@!$8:$]O!$5X$!#QOwi2i3_H!}}%ii2j3Hcq!s3$j!+&/<i2k1!#uF$k!s+$7!sQ=!sL%!$vk$!#Dg5!ur$7!#GJ37!#GJ'!$z:$1!#GJ3!#BG%}!#D}+!#GJ45!#GJ-5O1Q7}!#GJ>5!s],O2O1S7~!#GG%~!tB/O!#EX@!sO$8!uG4!%,>+!#IS$8!#uK6!#E-$81!#Eq+!uJ56!uJ/6O1Q81!uJ?6!s],O2S82O1S8!#wz$Q83!tE/!uK+!#F:8!sO$:!uM4;!uM+9!wn:!#D9$84!#FP+!uJ59!uJ/9O1Q8!%k\>29!s],!wn$8!%k\%85!tB/!wl0!t~'<!t~+:!t~:!$3r$86!#G:+!t~5:!t~/:O1Q86!t~?:!s],O2S87O1S88!u%&8!tE/!wH'N!%do$!s@%>!u%+!ti&9!t6&6X!#G[+!tr5=!tr/=O1Q6X!tr?=!s],!vr%!$Q-$Q8:!tU&!#H4'O2S8;Q7QQ7SQ7TQ7UQ7VQ7XQ7YQ!#DR=7\Q7`Q7bQ7cQ7dQ7eQ7fQ7hQ7iQ7lQ7nQ7o!$%C,!$2B71uf2!#=^0Vf2!$28,2!#=[N!#<LD6!sH,!$/Z94O6!#:TOF!uX-6!#60$Q1Gf1!$'c$!#98?F!&Zs%F!#8r+O2!#9D-!wj$OO1fJf@O!$HF$!#cMy!#8u$l3Hrl!s3$l!#8JB!#8pLn21!sD'2!s/$!s'$!sf%i2m3Hl!+=A$m!ss+0!#9eA!|S'1!|S'1o!|;2!#cx&o!{g%!sF%S8<!#cA'o!#cx3!sC%R!sC1!#cx2!t6,!#cx,!#_X1S8=!#>F%!#_g%!#cx,oO!#cx,o!t?02S8>!$&W=0!%HR$oO2S8?!#d2+!#b@+!sj&@O2Q7EO2S8A!u:%!#d2'oO1Q8>Q!s>'1!#d2&8@!#Jd5!#t6%O2Q8?!#d2$8=!#d2%!#v1%Q!#d2'!u>$QQ7E!#d251O!tp2!#d2<1!ve1!s$;!xp0!%BO+0!xp920!#5Y%!#h[$8B!#Bo'0!xp5B!wW'!sC-!$0I20!xp6!#d]2S8C!uJ&2!xp3!#i'$!$0I&0!t?02S8D!xp>1!$0I$0O2S8E!xp,2!v~'!sj'FO2Q7FO2S8G!xp1!t=$8DQ!s>'!xp,!#PV62!xp,E!xp&C!$0`%0!xp2!u>%QQ7F!xp62!$0`,0!xpA2!ve1!xn:!#h3$!xp'4O!%HA0!xp53!tK&!$O9$8H!x9+3!xp5H!wW+3!xp<3!xp73!u1+!#e&$8I!uJ&5!xp43!xp/3!t?02S8J!xp>4!xp%3O2S8K!xp,5!v~+!sj&LO2Q7GO2S8M!xp23O1Q8JQ!s>'!xp,L!xp6!#~I%S8NO2Q8K!xs&I!%My&!xs33!xs&G!xs65O1O1S8O!tv/!xv=5!vk1!xv:!xX/7I!we+4!xD4!sC%R!sC1!xD34!xD7!#m-1S8P!tp&6!xD44!xD/4!t?02S8Q!xD>5O3S8!sS&2S8S!xG,6!xG+!sm&TO2Q7HO2S8U!xG24O1Q8QQ!s>'!xG,T!xG6!#m%%S8VO2Q8S!xG&P!xG&4!xG34!xG&H!xG66!xG%W!tv/!xG=6!vn1!xE87K!#Kp+kQ82!wh+!#rB2m!w3&7!tJ&!#O-$!w?'7!xX<7!xX77!th+!$,J$8X!$,c+!xX27!xX/7!t?02S8Y!xX>8!}v%7O2S8Z!xU,9!xU+!sj&[!vX,!ta/\O2S8]!xg27O1Q8YQ!s>'!xg,[!xg6!+m[%O2Q8Z!xd&X!xd&7!xd3!uP$QQ8\!xd69!#7z,7!xa876!xK8!x+58!sm&8!x+08!x+<8!x+7!#R'02S8^!x+&:!x+48!x+/8!t?02S8_!x+>9O3S8`!sS%2S8a!x/,:!v'+!sm&b!x/2!td&cO2S8d!x/28O1Q8_Q!s>'!x/,b!x/6:!x/,a!x/&^!x/&8!x/38!x/&c!x/6:!x/-8!x/86Q!x,7!#Ks,!zS&e!}d,mQ8!{u,:!x0<;!x07!$aw+!$4I$8f!x0&=!x04;!x0/;!t?+!#W9%g!x0><!}6%;O2S8h!x,,=!v%+!sj&iO2Q7!}\$j!ws2;O1Q8gQ!s>'!ws,i!{^'8!wd%h!wd&f!wd&;!wd3!u/$QQ77!wd6=!wd-;!wd26VO!|c7!w'3<!w'7!#wP02S8k!w'&>!w'4<!w'/!#M0'!#WS&l!w'>=!w'%<O2S8m!w',>!uH+!sj&nO2Q6WO2S8o!w'2<O1Q8lQ!s>'!w',n!zZ'Y!w'%m!w'&k!w'&<!w'3!u/$QQ6W!w'6>!w'-<O!#:U?>!vV3pO2S8qO!|'=!{'&r!#U7%!wa0!w3%6u!#zt/!#xv$8s!#zt2!#xv5!s>$!#xv$8t!#rB18u!#zt5!#xv68v!#zt;!#xv68w!#zt/!tL&x!#zt2C!t|5!s>$!%V4$8y!t|3z!#zt5E!t|7{!#zt;!%V2$8|!u#3}!#zwA7^O2S8~!u8,7aO!#zS<!#x|$90O!#vS291!#zP;!%RM$92!uD493!uD692O2S94!u=295!#zS/!%$r$96!#zS2M!w>4!s>%!#xZ$9!$E%1S98!#ze5O!w>699!#ze;O!y<69:!v{'kO2S9;!v{-mO!#zP<!''S$9<!v{5=!#zP;!'$X$9>!u%5?!v{7>O2S9@!t}3!$EgZ6!#u>/!#a`@!t1$IQ2F!#a:-f0!z|&OO1f!te$!#rf|n3_!%iS%ni2o3Hc!%<S$o!#`IBi2p3_!%mC%p!#aDGi!#ajn0!#aj5!#3r-!$AH$g015HS9B!s:&o!$Ty1!$SA2!#[p-!zK$!%#o/!$Tj82!%$lM2!{{5!#66/1!t^2M!s[+!t^'J!t^?!sU$4!%$TM4!t^7!#5m?6L!$Oy/M!th,P!th>!#5M-!#Fj$9C!tsF9CO2S9D!vO86R!tW0S!tW,V!tW>8p!tE@8q!t:8!#EO,!#6X2>!wc/X!uy?!sU$@!$~4M!#>1$9E!uu9Z!uu0[!tS,^!wND!t,%!#=:$9F!wNGFO2S9!%0b1!$}BK!$|\D2<!$y2Y!${#<6d!$yOn26Q5lO!%W{4!$-E$!$xMk!vp<LQ1dQ6gQ15f5Q15f6!$w]&Q7;!%J=06Q1Ff2O2S9H!xt/!#sa3!$vnA!$v\'!#J:'@!#Fb'!yO&!#cG&!s5$!#J:/@!#J:-@!#J:'!{6&!#cG>A!#J:$@O2S9!#cG,B!#HW'!sj&LO!#SF0!ta&MO2S9N!#JL1@O1Q9JQ!s>'1!#JL&9LQ9GO2Q9!#c?%9!#c?&!'[`%Q!#JD'!u9$QQ9M!#JD5B!#JD,!s_$!#JD+S9O!#@[,!vJ'!u$1PO!#Nk3!#XM0@!uo1Q!vl0!$xZ'kQ!s@%M!s@-G!v[/!#Jb+!sY'!uP+9M!$sq'!xR0!st,!$sy$SO!$_+$!$sw~!$sw%!#J@4!#s[+!'ec0!xr-!#h>%O2S9R!+tc$p!#;T&!w{$!z,63!z,%2O!$m25!#my,3S9Sg02FdS9T!xq,8Of2!x]/Q8NO2S9U!#j$$1dQ16Q!s4+GQ8KQ9U!u9%!sA$!sn,W!%%e$!sn,VO2S9V!#eO$1GQ8SQ9VO2Q2h!uJ&!#_`%!xv%5O1!#=i/!#mu$9WO2Q2[!sT$!s<%2f4O4!$Y4%!{+47O1O1f4O!#RB8=!sL-!w$&X!vn86O3S9Y!t>&S9ZO2g034!$4{/!u&$6!u7/6!u72!#jh$9[!u7+8!s<%2S9\Q9\f5!#Rv/!#k/$!#CH1!#bQ%!#Rs3!}M&]!#CZC9!#CZM!#]~$9^!#C]=8!ts'8e!#R[5!#AG%_!#C`C;!#C`M!#]@$9`!#CcO!{e/!#Wp$9a!%>I4!sF%!%&f$9bO!#Rs<!#4b%cO2S9d!uT>4v!uMF4vO2S9e!w+89P!tt3Dp!#Vl$!z9&!&-K$9f!t{6!sP$D!sP+!#W0$9gO2S9h!u&>50!u&F50O2S9i!#E&=DO!#E&5E!z}4!s>%!$R~$9j!#E<CG!#E<M!$SX$9k!ts9!~\-!'jc$!x|4!sl0lO!#Tt<!$TF$9!$OB0!vu4?!vuG?O2S9n!#Ee?!#A|6!%D5;!s+%!$8U$!$8|+W!$OG0f1Q6_!$ONa2;!%lA0!%A$o!tHA!&%#&7tO1S9oO2S9p!%oD/S9qQ6d!%{'_9p!sr+rQ5e!%F/u!%CAX!%C6<9q!%C[C!%yN;9rQ5s!#J/1!%ITC2g01;5S9s!s7&5^O3S9t!%IW&!$R/W!#JtAB!%DCU>!}}%f1!#@>%5Q6i!$R=$5Q6jf6!#@W'!%D#15f;Q1!,m]$2S9u!#FT+!%op$Q1Gf4f5O2S9vf=!sB'6f3Q2Q!%DE$!~z1!~?-!%m]:!%CyV5:!#?b%G!#6h$!$G&0G!$G&-GO1Q5:!$G&>G!s],O2S9wO1S9!'Ro%9!'Ro%!$b;$O!#IW/Op!&?,/I!#IE-!tU,!%Cg2!sW$!%Cg2!sl:O!sW1!$/4,9w!#IU'G!$%k3!sC%R!sC1!#nb2!vW,!#P1,!tV12S9y!#<M%!,G4%!#P1,G!#P1-G!t?02S9z!#P1=H!#I&$GO2S9{!#P1+I!#ND'!sj&|O2!x#$S9}!#Ow1GO1Q9zQ!s>'!#Ow+|Q9nO2Q9{!#Ow%y!#Ow%!'}T%Q!#Ow'!u#$Q!y]$!#Gq3I!#Ow,!vD&!#s=:I!vN3~O2!s$7!#Nq/!zO&!#Nq&!w:0!#D0/!u~%:0!vy,fGp+01ZfMO?pB!#O0~!#O0&Q2@Q2^!#I=/f5!$~J$!#O,$6Q8\!$L?&0!$/N-O2!sb0:!sg$f1O3O!#hy$!&#%$9p+01Vf5f4f0O3O:i2q4Hold!sC$q!$IE$GQ9ZQ9XO2Q9T!#JR+!vR&!w]&dQ7LQ80O!#NZ'!#Jd&!sM&!$1Z%G!s5,!#K//!#NW':!#LF-8!wV2!$&^&!uH/O2f7!#NT'!#Ki&!ss,O2g02NBQ2d!s\&;!tM$f8O3S:1O!$Ks'FQ2kQ:1O1S:2!}M+84Q2m!s<&!%&],QQ:3!tf&:!yt%!u$+9!u$2!#LH$:4!zB%5g02N\S:5!}o$!t]-O2S:6Q!t2$:!#TQ:2k!sY&<!uQ$f9O!#T]'!#6S2!sM$=!t,$!ti$m!s90f:O!%k,$2!sh%!#8p,9!|>'p+01Xf0f8f7f6Q4]Q4`Q4dQ4fQ4gQ4hQ4iQ4k!#Ly<wQ4{Q4}Q4~Q51Q55Q57Q58Q59Q5;Q5<Q5>Q5@Q5CQ5EQ!&Iq<!#<;0!#EQAW!$W9/1!#Eh13Q5[!$mydhQ2=g01R4S:7Q1>Q!#?i'21O3!#?n$:8!#Eo~!#Eo?:!#Eo$:!yd$:!&?#,hO2S:;!#E-&:<Q5e!#EzY:;Q2=Q::!sr+=Q5j!#Ezu!#E`X!#EU<:<!#EzC!&?m;:=Q5t!#Ez1!&L^V:8!#JJ/!$]Y$!#F$YE!#F-x>Q1Gf!'+3$Qf0!#e],:>f!#=V%dQ15Q9uf!'J7%9vf7!s?,!#FB05f<Q16f6!%cr$!#4X&!&71&Gf5f6O2!&7$&Q!#_;&f3!tF,f4!%dX$!&8Y'!#FWQE!#F]U62Q63Q64Q65Q66Q!&1x$6B!s+$A!#CO7!&-}$6@!u?&6!#]l&!&,4/Q6:Q5FQ2wQ6=fIO2fDp!&,,$O@!x^$!#?/~!#?/$!,\6&p!#^E%8!#DJ7:O3S:?!#:3'@O3O1eS:AO5O3i2r3Hl!%\n$r!#>Y&!#=M,!#aW+p+01W!#95':A!,w<&Q1>f!$D|&9!#H7-QQ:@Q6P!#<9%g!tu,!sS-!#d~6!$n/+!,f{-f!$ng&:!t21!ug7;O3S:B!sS%2Q9D!tQ2<!tQ+:!tQ:!$mW+3!#@U+=!#@U-;O1Q9`!#@F'!#<t$O2f:!#@F$4!&qA%!$;,'!u$B>O3S:C!t4%!#k<6!$:w$:DO2O2S:E!uE0?!uE+!#|y$79!u-$!&yG%!s?$>O!&-?'!#?f%6l!{?$!yT+B!#m#&9KQ9d!#O?$G!ty8B!#K0$AO2!#I]5CO1!,~g$!#jP?!$;1%S:F!tS%!w$'D!w$/BO1Q7!#kv+!#s/%2f3O4i2s4Hnew!~?$si2t3Hu1!s3$t!s+$!%d}%!~8'F!u|,O2!uM$!v3+9E!u}1!%j//Q2QQ6q!u6&9bO2S:G!v8'9KQ2rQ9OQ9GO!#B:%^f8f!#HW&s!s+$t!s+$ef=f1f<f;f8O9i2u5Hful!$l]$ui2v3Hi!s3%v!$~a>w1a!~R$wi2x3Hg!t$%x!&5e&!sM&!$1j,i2y1o!sX$y!t_%!$m%>!sL+!u#&!v]'>Q9RQ9S!wg,5!wg/3O1Q6J!wg+5!s:%2f2O!$q54!'$n&6G!zF'!w^%Tp!$f;':HQ!+$c&22!+qR$!vk&>f!$^e&6E!'?n'!$iY$!s`%Ig01A=S:!sA-!#ot/!$2^2Np!$2^1!#H\%Np!$`[':KO!#otB4!#otM!$2p7!#oq,3!tp2M!s[+!tp&9!&-y>!sU%6!t^B9[O!#o\N6O!t`/9CO!#o8<!#7X%S:L!#kJ>!sW-!$KR$:M!v^F:MO2S:!%bY86U!tq/8pO!#o-9!%rJ+!$|g'!tu@!s[$!#~4+!#qg$:!&7CF:O!xU:!tM-!#o>2@!xU-6lO!#o+BB!xUCM!vJ9]!x=0F!tA+:F!w{D!#7D'O2S:P!u}GP!u}3!#En&!$C|S!#I8926!%#/:3O6S:Q!$3T1S:RQ2>Q!%c8<!s+$FS:S!tw'5Q1I!'ZN$!$Dq/!s+$FS:T!#WD-BO!%cX$!s5,faO!t,%!$+E~!$+E%O6!#6O21!#;/'!s5'Q:IO!-4o$Ph!#6A+2O1O1S:U!#6t+g03RDQ15g03RoS:VQ1SQ1TO1Q:UO2S:WQ:VQ:U!-Oo&a!sf%XO2S:YO!$X`1g01C<S:ZQ!#6p0S:[O2S:\Q16Q:[!sS$:Q1i!sp%]O2S:^!tv$SIS:_Q:WQ:YQ:\Q:^g01CYS:`g01FnS:aQ1>Q:VQ6EQ16g03T2S:b!t}+!#ID'!'6B$!#Lc+cQ:UQ:[g01FIS:d!sk$!%xm$>Q2JQ1>f0i2z1x!x~$z!t+$>Q!u;$f0!#:,%zS:eg01GMS:f!uP,!s0/!tC$!uj-O<S:gO<Q:`Q!u-1Q:b!t^%Q:gQ:XQ:]!sc&:]O2O<O6g01BUS:hQ15Q!#;g1!#;Y+:UO1S:iO2S:jO2S:k!wQ%!sV9:[!#5W$S:lQ:_Q:HQ:k!sQ:1>f!~A%zQ:e!yI1mO1S:nO2S:o!wt$TTS:p!ss$HQ2@p-0Q:!,/}$!s1%Q:HO3eO3Q:`!w2&1G!t,/!s4$!&}M$D>S:q!%1@$0O2O1i2{1!#@'${!wD'r!tx-!s0-!w<%!#?8+Q:jQ:og01D\S:sQ!#Rt2>!u\$!tR-!s19A!y3'@!tn%EBS:t!t|+EeS:uQ1A!t|&4O2i2|1m!sc$|!s+$bS:v!vk$C!zK'CO2S:wQ:iQ:nQ:d!z>,1>Q6E!z1%!tY7:a!sh&6E!';G$!v-'x!yZ$mQ:gO<OBO<O6f0O4Q:lg01H:S:y!}9,!$xP%!%f%$G!s>44Q!{T'!#AC0z!s5-!%hB23O1!%~x$!sd&zQ1F!+e_%!sp/!$vI$:{Q1>!#Bz/5O!#Bz56O!#Bz8!$q_$:|!#BzC8!#;kB]!#Bk=7O!#Bk58!ta-:4!#BkC:!tOC_!#BkO:D!#=T/!$^r+:!$SP>9c!tRAd!#>h8t!t:0P!wP29f!#Av?9g!tBAh!#AU=CO!#AU5D!xz4!s>%EO1!#CO@!sL$F!wNCj!t^7f>O2S:}!tY+f?!tQ1f@!tI3S:~!tL/fA!tD3S;0!#A_4fA!#A^2S;!#L%&9l!wM0!$`X+!$1Y/!$2H3A!$2HFAO2S;!#C$4!s%>!#6:2!%[q17p!%[z3LO3!'4z/!%\K2L!%\50WO2S;!sX%S;4!s[;!t++R!%\u2YO2Q7r!t==RQ!s|,!'6U,!'6Y-!%]947sf5Q!'5J$S;5!%FEC!#lmm;!&OR/!%\LG!'5d'!$3rY!'#0$;!tAN!sS+S;6!#mHF!uiD2Q!'/3+;!suD!%`EE!&TfS!#pT=6c!s_<!$6>VpQ5mO!$XJ4!u@i!#pG>!#p<S5t!&TTFu!vV>5v!u\J!'-:a^Q22Q!%fV+;8!yYD!t?-!#Pw;!$9tD!&\J%:]!-fO/O!'+~M!s+$!#rsfB012N!s+$O!#7xP!#DC,!$S@$4Q1>f0f3!#Cx+f3!#Cp$4VO2O2Q7|!sK&5!''<06f4O2S;9!'%P'Gf4f6O2S;:!#sW/Q!#P;+f7O2S;;f;O!#s],d!#s`&f>Q15f?Q!''Q$6!/%m$S;<!sQ,!''e$!#t0$!sq$=fB!sB+!t6/8O2S;>Q16f8!%gu&;?!sz%!sA$@Q;?Q15Q!sJ'!xA$!#<]/!s+J!''$y!$<[+=!#e]%!'Q:%!$<[0H!$<[-HO1Q5=!$<[>H!s],O2S;AO1S;!++t%;!++t%!&~L&!vr%!$;Q,!'S|+J!$<[3H!$<[6!sW$FO3S;C!s>'M!so>O!sZ/!#K@&Q!sZ82S;D!#`L%!',v'!$;b'HO!$;b,!%JO+!ui&E!$;b=I!#oX$HO2S;F!#q-+J!#mB'!sj&GO2!w-$S;H!$;b1HO1Q;EQ!s>'1!$;b&;GQ;2O2Q;F!$;b$;D!$;b%!,8e&!$;b'!u#$Q!xd$!#q'3J!$;b,!x|&!#q35!v5'!vN1IO2S;J!}+,!xM/mQ;A!vF0!$dG,!s@%M!s@4!t{+5=O3!w@/N!s0'!tW6fCfDfIp+01jp+01[fNfgf!s1$XOGpB!#_,'!#_#wi2}!'$3&!#78$}i2~!s8'!'%}$~i30!s8'5pB2130i314z!''k%31i324H!s4'2i338Hhuff''0!s8$3O4f0O4!&;%0V!#Wb,:iO2S;K!$EZ/wQ!#`#-O2S;LQ1@Q:j!xL,!#7@'!#a5&;!$dD%;KQ:j!x9/!ss$!sD$2QQ;L!si1O2!&[`%!#pm-3O1O1S;MO1S;N!#8n,!u314!/5W%;O!u22!sn+4!sn%P!sW,O2S;Q!zQ$AQ1C!se%R!uK?O!uK&OQ;R!uK1;P!sD%2QQ;Q!uK3pB012>!%x6'3O1g03U:!#W],:h!uL93O1Q;NO2S;S!#4X%T!tB-M!sL,O2S;U!uA+!sZ&V!#bN,;WO3S;XO2S;Y!uK1SO2S;Z!uN$SQ;VO2S;[O2S;\!t80;S!uT&U!s{/]O3S;^O2S;_O!#Zl&!tq+!t_/:zO2S;`!v{8!tK,`!vs$;^O2O2S;ag03UXQ;YQ;_!t#<!#aQ6!yH&bO1S;cO2S;d!u&/eO3S;f!tL6dO2S;gO2S;h!tR$Q:_Q;TQ;X!s+$fQ:p!s/$T!#b6%;TO!#b6&!s=$!#b624!#C/%!#_%,!s9+Q1>Q:q!s7%f1f0!-fZ$!#b9+Q;UQ;U!#_L%;UO2Q;WQ;eQ!#at8@!#atE!#a$$!#at%Q!#ao&Q:uQ1@!#aj+!sT$!#ae%Q;VQ;dQ!#c7^!#bO':wQ;NQ;c!#bDOx!z6$bQ!#j;8!sL&6EQ:eQ!#iv'3!#80'3!#iv1!$Ef$<O<OBS;i!#?`'!s-':c!#c7$!xc$\Q;^Q!xt$!s5$ZQ;[!s+$g!xr$ZQ;Z!xr'Z!xr,ZQ;Z!#h&B:r!z$$S!xH'SO2!w,&;i!tL%qQ;^O1O6!#di%;a!~z$!#pd0!#4i%jQ!#jI'4O!#kL,;PO1S;kO2S;lO2S;m!{R%!sV9:{!#<Y$S;n!ub$jQ;m!sQ:!|y7!#6S%oO1S;pO2S;qO2!vC$jQ;j!vC'j!vC,jQ;j!vCF!tI,!s0-!#ju,!$#w$;lQ;q!z_mkQ;p!z_SPQ;o!z_P!%h=+4!z_24!z_,O<O6f2O4Q;nQ!#jS-!%g2%!#jS3!s>&4Q!#jS1!$xz$;r!s5-!#jS2!&MG%!sd';r!#jS8!$w[$;!w1$!#jS-!#hp2!s;$!#hp-9!%3u>!sU%:!$-=M!%Wf%!#ae-!#jP/9O!#jP5:!t^/`O!#jPB<!$w,M<!t^7!#j_?9bO2S;t!#e#,c!tk,e!#fJ1;!%NM04x!#fK4!%NF64xO2S;w!#fO2x!tQ'fO2S;y!tQ-g!tQ,i!tQ3!%Mz05!%KU4;!%Ms652O2S;!%Ml2;}!#k,/!%N:$;~!#k02F!ww/k!t_2<!#j|6H!wz5S<1!tf6!sU+O2S<!#ii2<3Q:}Q:~Q;0Q;1!$U\1!~<$!$+d<!$'^$!#YNAFQ!$'60JO!$'6/J!-;8$!s]$!#K//S<!#Iv$!#K2k!s+$}!s+$~pB213!#J>$1!s+$!u4$33i345Hinc!sA%4!$'f$!#E|:!u7%!#E`$<5!#HR-!#C4$:K!#H#=<5!x]%<5Q:K!#H#1M!sD%;]!#4D%1!,_O&8R!,_:6!$a3$!t8&3!sQ-g!tD$!+KV&2!%qP+7O1O2fW!sQ&9!,v=%!'$0%!~I%Q!#5\+Q6KO2S<6O!'#;+Q1cf0!z:$12>!#=E5!#6:$<7!#<B+6!#=E-!#Kg'!%oq$<8O1S<9O2S<:O2S<!'aj%!se9;s!#=T%<<Q:_Q<7Q<;!sQ:!#=T6!t@&=O1S<>O2S<?!#=T$<7Q<7!#=T%<7!#=T'!s=$!#=TK6!#=T'6!#=T1!#|C$<:Q<?!#=Tk<9Q<>!#=TQ<8Q<=!#=TO6O!&BN,!#=T/!%t>$!#=T+4O4S<@Q<<!#=W/!#~u$<A!#=Z5!%4B%!#=Z3!sY&B!s5-!#=Z27!#=Z0<B!#=Z'S<C!ss0!#Lq$<DQ1>!$dfG;tQ;uQ;vQ;xQ;yQ;zQ;{Q;}Q;~Q<0Q<1Q<3!#zF%<O2S<E!#zF+!+;[,A!#zf%!#7n2F!#zF/!%+G3S<G!#zF5?!#<]2S<H!#7O-Q!#7L@!#j`@7Q5_!$df'g017gS<I!s@&24O3S<JO3!$dq'!%ZTC!~{%=!$]F%@Q1=f0O2S<KO!/:b$!&xx-JO1O!'\[$!#\P}!s+$}p!#883!ty,<6O3Q:w!s7'CQ1CO3S<LQ<L!uF/!u'&9O1Q6OO!/m?$H\S<!+4$%I:S<N!sd$=O2S<OQ:BQ!s7$g01I!,CW%2:O1g01J8Q!%UP0O2S<PO2S<Qg02T4S<R!{x$BQ<Of4O4Q!t2$!s6%Q<Qf!s7'<O!s7%g01JWS<!#7d$>!w'${Q!~o'!s5%f0Q1=O1i351fpB0135!tk%O1S<TQ<T!$55&!sd'<TO2O6Q!sz'Q<T!vH$Pf0O6!s$%i362!&RJ$3!'tx$kf0!x<&!s0-Q2r!#FJ/!#8f%U!#8Y&K!us%Vg01;X!sM0Q6KQ!#3S$<AQ<CQ!}wq<EQ<FQ<GQ<HQ!#?N|!z02!uE~!uE-!#CHO!$I-P:QQ28!%28K;Q22Q<J!%1}'!#DZFS<W!$I:'f1!-Hm%!#5a$@!+Ji$!#5a0!$II&<X!%s<1!#3g'!#E>C!s+$!xk~!xk%O5!+\6+cQ<VO3Q9BQ6L!#Ar5!#;D%Y!#@`+7!#Ar77!#@X$ZO1S<[O2S<\O2S<]!#Ar%!se8<!#w>%S<^Q:_Q<YQ<]!sQ:!#Ar6!t@&_O1S<`O2S<a!#Ar%YQ<Y!#Ar&Y!#Ar+YQ<Y!#ArK7!#Ar'7!#Ar1!#>e$<\Q<a!#Arl[Q<`!#ArRZQ<_!#ArO!&_c+7!#Ar17!#Ar15O4Q<^!#Ao/!#VQ%!#Al38!#Al,<D!s;-!#AZ28!#AZ1D!#X68!$l9%!#X30!#V>$!#X31!&&6%!tZ$4e!#X3C=!#X3M!$jB$<b!#X6=!'gZ'8r!tR'j!#X#C?!#X#M!%N}$<c!#X&>!#VK$c!v:/4v!v3+!#V~/!t_34y!tX@!+Uh/!ur,9g!t:/50!t:,!$Go>53!t:@54!t:8!#W0-!#WE1G!xi-<!$C@DI!w=B!+Sd/12A!#:`/!t[%5A!uo0B!tM+5!$^2>7j!x]F7j!#]W3<WQ!#9:8K!#9:,K!-fz$pB!#9:~!#9:=2Q75!#TT%8!#4-$!#V1$Qf0!$wR$:?!#TB&f!,G&228!#7c$d!#6S%!#M,%eQ6NO2S<ffC!'A@-<f!s>$Q8`!#Un':?!t@/!t+3:!t+%g!t+&!#3E$9D!s'&!#V&+f0Q1cf3!'BT/!sp19!sp%h!sp&!%6o$<i!uW%!s'$!#XQ$!-iv%Q9!#5,%1S<j!#ZG,!s{1;!s{%k!s{&!%[P$<lQ:L!$u`$1@Q4_!#v0,<m!sA$S<n!#|F7<!su%o!su&!$j0$<p!sm$e!sm/qO3S<!+c$%S<s!#70&lQ<m!t#,rQ<pQ:!wM$t!s4$q!s4$O3S<u!{I&<u!tT6=!tT%v!tT&!&=L%@Q<b!#\f-!sh%g02kK!tG%Q:Lf0O4f!$sX+10120!s#%!|H%Q<jQ<s!s`%f0!#@25!v_&w!#>x+;!#@2-<kO1S<xO2S<yO2S<z!#?{%!sV8!#:&-!s~&!#qW&<|Q:_Q<wQ<z!sc:!#@56!x[&}O1S<~O2S=0!#@5%wQ<w!#@5&w!#@5+wQ<w!#@5K;!#@5';!#@51!#;d$<yQ=0!#@5lxQ<~!#@5RkQ<}!#@5O!&t&+;!#@51!$r{$!#@5+9O4S=1Q<|!#@8/!{f%=!#@;6!&=|%!zz$!xW/!sY&3!s5-!#@M2<!#@M0=3!#[%+=4!ss0!#>{$=5Q1>!&p]H\Q!+jG%!#;,,!$u8,!#kj$=6O!#Zn/Q7[O!#;@>7!'}BF7]O2S=7!#<m75!'Y&/9~!#>%+!&-`>!$8m'KO!#f]&!&;L$=8!t^F=8O2S=9!t^2!&s^-!#=0-9;Q9=Q9?Q9!+#FU!'~`E!$S\D!01$+=:!$J>B!'|,D!'yn,!%>@9;6!%=nY!%=bpG!$o&%Q6hQ6k!{x%!$IG$3S=;!%<=T!'xcb!&>I$=<!$?F%!-Mx+!#:C$f!s;&!$FE+OO1Q=<!$FE>O!s],O2S==O1S=!/MO%=>!tE/O!$FE4!'1s+Q!$FE3O!$FE6!sW$!%[z2!sl:O!sW1!%[z,==O1!sb,!sC0m!sC&R!sC1!%?Q2!vW,!$G>,!tV12S=?!~@&!-=9'!$G>'OO!$G>,O!t?02S=@!$G>=PO3S=A!sS%2S=!'ZA,QO1!wQ1CO2!x&$S=!'ZA1!xD%@Q=!'ZA2=CQ9@O2Q=!'Z&%=?!$GA%!&F@%Q!$GA'!u&$QQ=<!$GA5!-CN%!tY,!#@e+!zK'@!v8,!y95!s$3!wb'!tG+=<!%[z'!w:0!t+-=!sF,O2O2S=E!%[x$bfU!'x{/!#i2~!#i24!'vo%!xN$4_!#FD+!$7?&LO2S=FO!#wV,<t!#wV,!se%:L!sE/!st'eQ:NO2f0!#Di$!sU%!#Un,!#@s$!#Un1!#={%!#P'$b!#UnC>!#UnM!%|a$=G!#TB=!#dO-!#60'!$hJ:7q!$hJ+!'F`1!%#d$O2S=H!$it@7q!s/&=H!+x?B!$hd-!%v$bg01Q3S=!#qS$!#8k$CO2S=Jg01QVS=K!-Uh$3S=LQ5_Q!%Wx$5h!%Wm$=M!%WmI!#<r?!#s-$!t$%!%q_&=N!s-$Q5_Q=L!t34!st?=NQ5_Q!#st$=M!sl$!#gS'!#<^NQ!#;n+!{3$1cQ2rf2!%^O$!~S'QQ2r!'2?%!~i$c!#N>,!+7%$!{h%!+6d$f3!#MQ+!#<7:f0Q8tQ;w!#NR/!&:Z%T!s2'2f;f8!'2e&i376__sat!$,5$7i38!s6%!~<%8i39!s6%!~F%9i3:!s6%!uq$3:i3;!s6%4!s6$;i3<!s6%!$R6$<Q=Fg03<RQ:LO1O6Q<ng03V!#R9-Q:LO3O6O!vp%ki3=7Hposbrk!sh$=!s+%i3>2Hp!s2$>i3?6Hspl!,Eg$3?!vS'wQ<8!u^&!$~/%@Q<!$LW,O3!$/_8!#dA/O2S=!$Q3$S=P!t$-Z!sS,O2S=QQ1@Q:|!$/t==!$Pu%=OQ:|!#8:-!ss$=!$Pu%=!$Pu1!tj3!#[<+!#Tm$=!,K=$S=Sf3Q15Q=S!#6,&eQ1@Q9]!t`6!sx1!%j5+!#Wn$=T!#?]-<i!sm$^!vT1!sh1!%T7+!$=%%!t_$U!%Pv&!sO,!#O'/O2S=V!t9%<rf!$M>$7i3@2HwpB013@!'7^5!#UX+!'7^-!w$+!+P+%=RQ9]!w$2d!sD%2Q!v7$!wk=T!si&TQ9^!si2h!sD%2Q!v3$!v,-!ua%!si+V!si&VQ4_!si2o!v&,!'E3+!&hm&2QQ<p!t#0!,E0'!s\+=!s\+!#P_%W!v`$g01?JQ<vQ=W!tK%2w!s4,!#X@'vO1S=XO2S=Y!$Z1'!sD+!~}+>O1O1S=ZO1S=[O2S=\!sN$G!#3J/?!sK%]!th,?!th+!%FB%S=^!%:1'>f0Q=GQ:!t2-Q:h!s{&=Z!sl,>!sl+>!sl'_Q=\!vp&_!#Z,5!#<l%`O2S=aO2S=b!#Xq@=_Q=_!#V?%=_O2Q=\Q=!#qkl=[Q=!#qkR=Z!sZ&!#X\K!vE0!#X\/!vU%!#X\%f0O4Q=b!#^[5!#m^$=cQ!#]F'?O!#^[,=]O1S=dO2S=eO2S=!$YN%!sV9!wT/!s~&gO2S=hO2S=iO2S=jQ:_Q=cQ=f!s+$iQ:p!s/$c!#^$%=c!{U$!#]qE?!#:X'?O!#]q0!%L%$=eQ=h!x;mdQ=g!x;S]!sZ&!x;L!|H0!x;0?!x;/O6f=O4Q=j!#]n/!%N[%!#]k3!&O[-!wg/!%P:$=k!s5-!#]k2@O!#]k0k!#w:8!+Et$=lQ!#w=1!&Uo$!#HM1!&r`5!s>$!/'q%!#H\AE!#H\M!#^W%m!#]U7!#Oy$!&B\1!s;%!&B\4!s>%F!tpC!sL$!&BYB:0!#J<=8~Q91Q93Q!&r5'6>!#a-2Dp!'N{/!'kw$=n!u%2!sP+!-s&'!&rJ%=o!u;@!s^+!'bA/O2S=p!#`/FpO2S=!&dr>N!w81!t0-!u51!s>$P!w8B!#Rb'!ti@=<O!#weB1!%V;,!-kO$=r!#eF4!sF%!-nH$=s!w76!sI'!#NX%t!w0D!sW'!-c3$=u!w%GuO2S=v!uI2:S!$Q/1SO!$Q//S!/Nz$!#IP$!s+$!#UZ~!#UZ3i3A4Hl!#Jh%A!$Pw$GQ=_Q=G!#?f'2wQ=]!#7i/1!#wh'!#?V,@!#?V$w!#>h+@!#64'!&`G&:>!#wh'2Q!$m`'!#6H,S=x!#uO,=yf8!#x2'=^Q2QQ=y!#B]/!#;}4!#6<%z!#;M+@!#;}/wO1S={O2S=|O2S=!,0#%!sV9=kO!#sH$=~Q:_Q=zQ=}!sQ:!#9X-e!v00>0O1S>1O2S>!uy$p!sn$z!#<F&zO!#sH&!s=$!#sHK@!#<U'@!#<U1!#9N$=|Q>2!#<Ul{Q>1!#<URwQ>0!#<UO!yG0!#<U/!yW%!#<U+>O4Q=~!#<U/!'0>%!#<U3!s>&!yZ%l!s;-!#<C2A!#<C1l!#<C8!&jt%!#<@0!%K=1!s;%!%K=-!#;4/!#<18F!#<1M!#;92!#<-2EO!#<-5!$`k-!#;4/!#;w8H!$4cM!$`e$>3!#<1=!tm%7!&]M/9!$3O+94!#79C!uq%!'/p$>4!tjF>4!vC:=n!tT/=o!wm,q!#<qFP!#<q'!'/#$>5!t[G5!t[:!#<Y-!#<n1P!yX/<!#<_CR!wxH!#<<->6!#<qC=s!vJ0t!t_,v!#<3I!-o[$>7!vCG7O2S>8!tc1!#u0:!#u<9!s%-!%P?5T!%OD:SQ5O!#eZE!s+-6_!&>[-S>9f7!sL1Z!&]>-S>:f7!&]M1!sz5!&?@&!sp'!+{>$!v4$;!se2!s4-!tG,!se2!sk/6O2S><!s]3!sw,!'puG!%QVr!&?2%iO2S>=!%PFH!+0Z,9oO1S>!#V^$>?Q5_Q!sk+S>@!%Q|Y>=!%Q|/S>A!'#I%!%QR`!,Yl'!+Q%$>B!&_~/!t&`>B!$^}+!#j#$9p!&Dk$21!$^u,!%S`c!&c1'5!-R]$>C!vB+D!%Q4p!wgG!$'J'>EQ5m!x[Z!,'^$!yL-F!%Ron!tIA1Q22Q!vb-G!&c<'!%T}ut!%S|T!,]0=wQ>E!%T}C!%|K8BO6S>H!s[;>F!s^;CO6!v7I!wR^!#40H!z>&!,[V,>I!|la4Q22Q!&Mb+>J!suC!+dH,!vM:D!$38&!%V?di3B4__x6pB013Bi3C4__x7!s4$!$3lTB!%V[,B012Pi3D5__p12!sw$D!#>'\!%V|-2O2S>K!#I@$f6f!#m\+6f2Q1FO2S>L!&K%&G!%Vl$!sS&7Q2QQ1@f5!$+U-!#pg-6Q1F!-7d$!%Ak$9f<!t&%!%WA$!%Vk'Q;>f!,P\,!%W2%!,[I/5fDQ!%W%0E!s_$=fF!s9&;?Q;@Q;?fK!#BH-!s+P!%VDA3!s>$3!$77S!s+$!,ZR/!sn$Df0Q5!+At'!#EF,!#D3%M!$2z%!/>A%!$7R0T!$7R-TO1Q>M!$7R>T!s],O2S>NO1S>OO2Q16Q>O!tE/O!$1//O!t+'!sH,3!tU5!$7R2!sW$!$7R2!sl:O!sW1!$6V0!sZ12S>!'s`&!/1#'!$6V'TO!$6V,!s3$!vZ,S>!'s`>U!%Vn$TO2S>R!$6S+VO1!vR1SO2!w'$S>T!$6S1!wE$QQ!s>'1!$6S&>SQ>8O2Q>R!$6S$>!'sC&!/C<%Q!$6S'!u#$QQ>!'<K6V!$6S,T!|r1!#`E,!v5'!vN1UO!$6P9mQ>N!vC0!wW+k!s@&M!s@4!tx+>M!s;'fA!w~$fA!#]u/T!#Zk$V!#]u+T!#WT'!uq'!xO-!#TZ,!uV%!s2+!uM7fBfEfDfUp+01gfZfsfvp+01dOLpB!#aO~!#aO>E5Hgood!s5$Ei3F3Hl!$'C$F!s+%O!#7W$!%h,$7!+7$F!'U19=P!$8Y%=RQ1>Q!1=R%AQ2GQ3jf0!#7U%W!'qo+g01ffS>X!'r%-!&lJ,f0O2g01h?S>Y!ym$lO1S>Z!z~$N!sW+!+FI&O!$%C%>[O3!-DG1!t,+!#c;&S>\!,3++!s2%2AQ2B!-Nl%!u,'f!sa-Q!tu<!#\Z$!tEF;Q2@!1@]$p!$nE'3jQ1F!sh%4TQ1FO1O6Q=R!,/X$T!sN&p+01i!#dn$2G!%6<%7O1!so-3S>]eQ>]!u@$G!tw/GQ2Xf0!z`&<O!&2I&>S>^!sS&:6Q>^!v&$!&U%+86!}F,g01enS>_!&mx+!&m>%1!0IU$!1c51<O!&Md&1S>`!w\&!$_F+!sk+>!t_$f2!sk%!0JI$!$?0%C!sO$!&SN&@O1!&t+$!u/'a!x&'cQ>ag03Vi!sP&?O1f!#gq6!$'F$>b!#fn+=O1Q=YO2S>!/v7%!sC3!#g^%!&by%S>dQ:_Q>bQ>c!sQ:!#g^6!$_8$>eO1S>fO2S>g!#g^$>bQ>b!#g^%>bO!#g^&!s=$!#g^K=O1!s0/!#g^,!$`H$=YQ>g!#g^lXQ>f!$\$RvQ>e!#g^O!$0A/!#g^/!+L,$!#g^+;O4Q>d!#g^/!&Z1%!#g^3!s>&!#g2$`!s;-!#g^2>O!#g^0`!#g^+=gQ1>Q8sQ8uQ8vQ8wQ8xQ8zQ8{Q!'ne1!+L~-!#_^$;IO2S>h!#_a,8O!#_a&6?!#_a0S>i!#_d/=n!#_R2S>j!#tb6!1^i2AS>kQ96Q98Q99Q9:!#aF59<O2S>!-M],9>O!#vp0=rO2S>!#ig1S>n!tq1s!tq5o!tq7sO2S>p!tt3q!y-$!,2p^!%}C:<Q28!%+WD!tM$JQ15Q2FQ!,2d5!#3`$S!#7'$aO!sh%!$qd~!$qd:3Q:Cf7O6Q:Ef?O6!#5v+!#5L%EO3f=f4f3f!/R:%!'$a'@!{C$f4O3S>!v|$!'$a,>rO1S>s!{p+9EQ2m!s<&t!|-,QQ>t!#fX&s!#AY$!#;H&>O1Q4!%mw%5Q!'$J-!tF%O2Q!sp$!t3%!'$G>A!uD$f5O3S>uO1S>vO2S>w!#Ec&!#JU-!sV$B!t3$!tX$m!s90f6O3S>xO1S>y!'$V@!#37$2dQ>u!v7/>v!uq+6l!v/$!t^$z!v/0zQ>w!v#/?O1Q<c!v#7!uO%O2Q!sh$!t'%!v#9!u'%{O2S>|!un<C!sz$!un0!s9%f7O3S>}O1S>~!unA!tp&1>!sy4>~!$T[,9Q>{!t{>}O1S?0O2S?1!t{<D!w]$!t{0!s9%f8O3S?!'qQ$!tx6S?3!-tR$d!v3$!%Q'+?0!#?81>_Q?0Q!#?Q'!x6%!uS/E!uX$!tQ0!s9%f9O3S?4O1S?5!ul02kQ?2O1S?6!ut=!s^%7!vn'!uq6F!uc$!tF0!s9%f:O3S?8O1S?9!wn;S?:!$Hc'?6!ui%4[!uQ3!t1,?9!u80?7!u0>!tH$;O2S?<!u3<G!vE$!u30!s9%f;O3S?=O1S?>!u3=?f6!&Pg$i3G2HzpB013G!$I|$!w~/6!w~04[Q??f0!1n-$!u?$:!&nT/1!+\+3!+[W/F!zl&!#4w$MQ>y!}f0yQ>|!}f/!$'z+!#OU$!$-Z%!}u5!#3[$O2!sw%!t2$?3!|X/!tK%?0!t=+!#X~-!'X#$?@Q>~!t]0~Q?1!t]/A!t]2!$=J$?A!t`7!}e%O2!sz%!tG%!xZ6?6!z\>!{|,?5!#33>Q!zG%!uY%7!v~,jQ?9!uG/?9Q?<!uG/DO1Q8y!u57!zt%O2!sh%?;!zi>!y~$BO2S?C!u@<H!sz$!zi0!s9%f<O3S?D!#3i:!x/-6Q9kQ?>!uF0>Q?C!uF/EO1Q8|!uF7!|#%O2!sh%?B!uF>DO1S?E!w]>I!sw$!uC0!s9%f=O3S?FO1S?G!uF=Q!#3#1!su,?G!#3#0E!tt>F!{q,!tq6J!w$$!tq0!s9%f>O3S?HO1S?I!tq;!$;I$5:Q?G!w40I!tM-!sh$J!tN$!wD+HO1Q>3!wD7!tJ%O2Q?IO2Q?JO!#?MAK!v6$f?O3S?KO1S?LO2S?M!ue<L!t3$!ue0!s9%f@O3S?N!yu?!uW,2mQ!t<%OQ?M!uO/!'J32I!#45:!u-%O2Q?OO2Q?L!x->NO1S?P!x1>!t8$K!uJ0!s9%fAO3S?QO1S?R!uM;!yz3!ss,?R!yz1P!tr>!$t;$?S!tr<!$2C$!tr0!s9%fBO3S?TO1S?U!y}A!ta$Q?S!w6/K!w62K!w6;!$3k%2Q?UO2!u%$!#cg%!ys?O!v/$fCO3S?VO1S?W!wL>P!t5$!uX0!s9%fDO3S?X!yp=!tz3!tE%O2!y}$!#hN$?W!wC>XO1S?Y!ti>Q!s|$!ti0!s9%fEO3S?ZO1S?[!tl9!y53!sq,?[!y51Y!tp>!t0$\!tp>!x;$P!tp0!s9%fFO!'KF=f0!vW0!tk%O2Q?[O2Q?\!xNCS!s[$fGO3O1S?]!tn>T!t`$!tn0!s9%fHO3S?^O1S?_!tt9g018JS?`!ve0!sv,?_!ve1]!ve>^!#7p?U!uI$!tr0!s9%fI!vb=f1f0O4i3H5Hpos!#gc$Hi3I2HR!s2$I!#gi11!+?=33J3Hhi!sS$J!'3o1!sS6K3Hlo!sS$K!sSEL3Hop!sS$L!sSC!#i@/!#E1/i3M1!$nn$MpB212ti3N3Hn!#FD$Ni3O4H24!sl$3!#{B$!'4T&2XQ:!0UG%!$jU$e!#ea+p+01`O6!#f=%!#iU$6i3P4Hfin!t;$Pi3Q3Hh!$NB$Qi3R6Hz!'7E$213!vz$2uf!,6-/!#n@$7O!%vn49!0m2&!sS38!sS6!#s|37O3!se$!%wS+!'Z/+9O!/Nn-!s{%:!s{6:!1T^$!#ee5!'|<$?a!#du+:O!%C4-gO1S?bO2S?cO2S?d!u;%!sV9!$H_-!+^X'O2S?eQ:_Q?aQ?d!s`:!#f/6!%JU$?fO1S?gO2S?h!#f/$?aQ?a!#f/%?aO!#f/&!s=$!#f/K:!#f/':!#f/1!$qA$?cQ?!$d>l?bQ?!$d>R<gQ?f!#f/O!$sU/!#f//!wS%!#f/+8O4Q?e!#f//!%Z^%!#f/3!s>&!y\$<{!s;-!#f/2;O!%\@0{!#f/,3Q!$NX1!+Cb1!#gB/!$FE$x!#5>,!$NX8!+CbB!,Uy/!$NI2!'6o1!#Q',!#Mt&A!tO?!sU$!'6oB7!,rV3!&4x?=!%Ci/7!+E9+=!,t1>7^!tRA_!u{89~!t:/;I!t:,!,se?>!t:@!#j^/!$M`2K!w71!s;%L!w7-!,SH/!$M`8N!w7B9!%Gb2!&4+-!$RH%m!$RH/<!tM+!+W4/!tM3=r!tF@>!$jS1!$6+V!$Lg1;!&u\1VO2!&vA$?i!$L}%S?j!s[&?j!$M1C>9f5!s7'Y!/+#/?k!$LbA5Q5[O4S?l!s]/!s2/!$Kfr5eQ!$JD>>AQ5jO7S?m!$?[D!$G#D!$?9B5_!$>@+!$D&p>EQ5lO7S?n!$BT=!vA;!'dHU>G!-G:+?o!$FJus!$Fdq!$FJEw!vY>>H!$EoH!$DTD!$D#D!y\@:;Q5_Q21!y\J!#vK-!$EuA!s}/S?p!$E0j!s+$!$Dl_p!$Dc\dQ!+S{$4Q1>f4!$DR+>L!+/l$S?q!#6t$f4O2S?r!sP+!0A',6f5f3O2S?s!-w?$5Q1Gf3!+0^%!'h|'5Q7y!+/{&S?t!s,%u!tP&!&tB&!$DJ';!#qe-fCQ15Q;:fD!s9+Q;;Q16f7!&t'&?v!&v0$7O2S?!&2_%f8!#Hg,;!%;u%f9!s;,S?x!#9z-!s+P!&tFy!s+$!$Dt+!#Cx$>!,T#&!$d9%!$D_0PO!$D_,PO1Q>!,T#?P!s],O2S?yO1S?zO2Q16Q?z!#>8%!0b7+!$D_0!$fr+R!$D_3!tU$!$D_2!sW$!$D_2!sl:O!sW1!#as'!sZ62S?{!#N=%!0a$'!$D_'PO!$D_,!s3$!vZ,S?|!$D_=QO3S?}!sS%2S?~!$Db+RO1!vU0@0O2!w-$S@!%VN%!$Db'PO1Q?|Q@!%Vf,@Q2QQ@0Q>mO2Q?~!$Db$?{!$Db%!%#-%Q!$Db'!u&$Q!xd$!$Db3R!$Db,!x|&!{4&!$Db3R!vQ1!s$3!w='mQ?y!vC0!$D_,!s@%M!s@4!tu+>6!s;'fC!$?%$@2!#L>/!tr$fC!wa/!s>'!tu7fDfQp+02!0/[%Vfofr!%U<$`!-x%&!s+$!$,U~B!&Pd>!ux&!u#%<O!#UQ-!%kS$=2Q=4Q!%iwM!,[V9>hQ>iQ>jQ!$4:1!#H2->lQ>nQ>oQ>q!#8KV!$lk4!#Fl'!$mK5!sB,!$m/C!#FI%2Q!#Fl5?l!-hH/!#FW~!/I7A!$jJ$!$dp'!$dj]!'=E-!+':H!#GPa!#?s$!'6_'!#E0p!ueF!,tk+@3Q5l!'@xZ^!%m]0@4Q!#GP~!#GPk@3!#GP\@4!#GPK!#Ep-!sH9!'<FD!wF@7u!#GPO!'=:,!#F{~!#F{~!#F{@!2L|+6f!$Sx$!+Op%!#Fu'2!'<O03f4O2!#Fr,4f3O2Q!#FZ$!#FW:16!+P1$O!#F]21G!+Pf$!#Fc'7{Q;@Q?xQ15Q5|Q16f9!/@>&!#F6~!#F6m!#?w%9p!%??'@5!#?O%!1-a62!1-a-!s3$@5!#FH>Q!s],O2S@6O1S@7!#B#$@7!tE/O!#FH4!%nd+S!#FH3Q!#FH6!12P+!#FH,!sl:O!sW1!#FH0!sZ12S@!/?L&S!#FH3Q!#FH-!+ur+!uf&!/?L>!16S$2QO2S@!/?L,S!#Dj'!sj&;O2!w'$S@!/?L2!wE$9Q@!/?L2@;Q>pO2Q@!/?L%@!/?L&Q!#FE2!u#$QQ@5!#FE5S!#FE,Q!#FE@S!vN1O!#FE;@6!v@0!#FE,!s@%M!s@4!tu+@5O3Q!#F81Q!#F8/!w|$!t^5!sR,fDf!tI$3p+01dfWfpfsfH!$Lg$!#F8~!#F8R!#mT,!#tc+!%gD-!z{$<!z{-!-E#4!sD/!|G/<O!-E#2!,MI1!w{,!t=6!sM+!s~$!,}h+W!tD,!#394<!#39-<O1Q6W!#39><!s],O2O1S@=!#36%=!tu7O!&q$,!tq,?!y/$B!u:3=!v35M!s>+!s_+3Q7P!ux7>!sd:>!sd+@!v8'!wP/>!wP:>!wP4!so1!uU4!sE,!$Ar$@>f!--o0@!to:!-wm+C!to7A!to:A!to4!so1!y?5!#rb&!sK&D!t<7B!t<:B!t<4!so1!v'2!sC,!%Y\$@?f!-N20!+vO+F!tU7E!tU:E!tU4!/}S+G!tU+!ss2F!ss:F!ss4!/}v+!1]d2!sA-!1]d&;C!sw3I!sw4!+`P+!1\b,64!sG,!/S81!t>,!s?,!3&m1f!sS&!t82!-'5/!%S;+!#:x5OO3S@@p+02NO!$1q$!t#%Qf0Q=EO2Q=A!$id&fP!&JZ2!1Vq,2!1Vq9!s>%O2S@AO2S@BfY!&LO-@BQ@AO2Q@@!&Mc'!s\%OO1!t[/!tG+f0!t?+P!t?-<KO2S@CO2Q!s'$?}!u&+!+OA'!&O+0!u?+!#7\&1S@D!t#&O!u@4!#<;'S@EO2S@FO2Q!s'$=A!u-+?}!u#6!sz+!#='$!s_+!&O\0gfF!tj5!sa+P!sa1!$/0$9BQ1f!$/65!#?n%G!$,|+!&1k+!%qd-Q!ui%HO1S@IO2S@JO2S@K!zQ%!se9!$/E-!&3Q,S@LQ:_Q@GQ@K!s`:!$/E6!tO&MO1S@NO2S@O!$/E$@GQ@G!$/E%@GO!$/E&!s=$!$/EKQ!y;+!s0$!$/E,!wN&JQ@O!$/Ek@IQ@N!$/EQ@HQ@M!$/EOQ!#AT-!$/E/!wS%!$/E+OO4Q@L!$/E/!#fT%!$/E3!s>&!z8$!xN/!#g;$@P!s5-!$/W2!1K?%!sd'@PQ1!%W@6!#Hc%QQ!$/i1!$F>$!$/i1!1@m%!$le,!s>%!%0?%!#N9-!$/x5W!%WRM!1B6$@!$02>V!tp2M!s^+!tp1!s>$X!tpC!sL$Y!%WdM!2v^$@S!$0SO!#6w-!2os&!$-3+!sC-]!t+%T!uC2!sI/!2ro$@UO!%hfD!sW%!0{j$@V!uYF@VO2S@!-~W<Dp+02`!#:c'`!uA7!sJ$!0n4'2a!tL%X!uH6!sP$!0fd'2b!sP%YO!%oAGc!s^+!0nb$@Z!uVGZO2S@[!$2o=b!yt1!t0-!u51!s>$!0jQ$@\!$3%Ce!%YcMe!s{%]!$3;C!%Y,-f!yk9!sC%!0f>$@^!yk8!sI%!0a~$@_O!%oSJi!sW%`!w;G`O2S@a!uF2!+pX3!#j>$!'1zI;!'u\+1f!'u\'!#`&:Q4qf!+V6$!#QS~!#QSEO2Q4r!#>]5!#7~%!%+d,R!#>]7R!#=4$cO1S@dO2S@eO2S@!&'U%!se9@!$[&%S@gQ:_Q@bQ@f!sQ:!#>N6!t@&hO1S@iO2S@j!#>N%bQ@!%,v&@!%,v+!s=$!#>NKR!#>N'R!#>N1!#;G$@eQ@j!#>NldQ@i!#>NRcQ@h!#>NOR!#>N'R!#>N1!#z=$!#>N+PO4Q@g!#>N/!#^Z%!#>N3!s>&!#=h$Q!s;-!#><2S!#><1Q!#><8!%CX$@kQ!#><1UO!#><5V!#5T,@R!#>,CX!#>,M!#=52!#>&2WO!#>&5X!t^/S!#=sCZ!#=sMZ!t^7!#=p?@T!to/@U!th,W!#=5I!%^]$@l!#6HFlO2S@!&/28@X!tW0!/<T+!#;5/!#<=;d!#<='!#:s%n!t^GnO!%ne>cO!#<:5d!x+/]!#<$Cf!#<$Mf!u0%o!#<$C@^!vJ0_!t_,a!#;EIj!t9%!&/uF@p!vC4!#4z1!-tvAZO2S@qO3g01Li!%Ac$RW!s@$!3}\7m!%AS+!s$$!$Hp%@r!$%&9@qQ@r!$%&>!+?0D;!%gW`!&TR1!&V-$=JQ=KQ1eO1O3S@sO3Q!s'$5_Q@s!#~NJ!0M+Dx!#yrd!#x~,;6!#xxd!y33!#w;&!#W$$f1Q1gO2!s'+3Q?sQ7z!$?C$6O2S@t!s5$4Q1>f6Q1!2`j-!s+A!#v/=!-#n'!1#v'!s0$!#3?$j!#3?'jO1!#Xo/!2v5$ifGfJp+01Hp+01Kp+028O!0$<$!#m@~!#m@M!u%-!#S~%F!#^41SO!+z-'!#C;,!#<3%u!#B%+TO1!'~r%!x:$>fn!#]|'G!+c}4!#=k%G!s5,!#4|&!#]m+v!#=Q$hQ15Q!t83!#DM'>VO1S@wO2S@xO2S@!%-R%!sV9@!&3n&@zQ:_Q@uQ@y!sQ:!#D>6!%X%$@{O1S@|O2S@}!#D>%uQ@u!#D>&uO!#D>'uQ@u!#D>KT!#D>'T!#D>1!#W=$@xQ@}!#D>lwQ@|!#D>Q>VQ@{!#D>O!%[@/!#D>/!%[P$!#D>+RO4Q@z!#D>/!#Yo%!#D>3!s>&!#[f3!&?%$@~!s5-!#DP2!1vG%!#DP'~!#DP8!#C{%!#DM0!#Bm2!#CJ+Q!#[c4!1g<%!#<=;!sL%Z!#D\M!#B|7!#D\,YO!#D\5Z!tm5!s>$[O!#[`F\!#DkM\O!#DkSV!#?n/!,df8!ur%!06+'!#@,A!sT%!#YA$A!,hlFA0!vr:@!-,2/@!&Jz;!1>Z'!#W`$O!#Z\G!187'!#C;%A!w,GA1!#EE?eO!#EE5f!xm4!#Xb,!#ETCh!#ETMh!xm6!#EQ5`!vt0!+~B6!#E:&k!xaJ!sT%l!vf%2!vfG2O!#Eh6!+{2k<!&%}F=!'Xu'7SA3!#Ay'!$@B9;6Q?p!%SpI!%$r,CO2O2SA4!%IQ'f!$4L-f!$+K,!v-05f0!#9n%jO1fFO!%T@~!%T@1!#@=>!%Ke&!#=>,!$6h,!s;,!uJ,!sZ3U!sZ7UO!$}04!s@%!2#[&SA5f0QA5!#;&%!%G8%!sO3!si+!&hv+!sC$W!tC'!#B1%!s;,!&OA,@Df0!#BY%!t2$>f4!#Ar'0!#w++wQ@D!$5Z-!s},!$/&&1>Q1>p-0!%yR$4bQ5zn0112>0003!%,E'!|,'=SA6Q70!'3r$6!sX$[Q5zf0O2SA!+GF$!xe$3G!#CZ%k!,9z30!,9O-36i3S5Hhu!4?R$3!y>$3G!s+$>!s+$=!s+/!vF0!2SW'!,@Y%!%sB&O!#?$'!#{H%!/?V&!,LM+3SA!0^?$!/z862V!'n>'!$XY03!sY1!v_-!s^&!'7%&!sW3:c!t_,fC!%m]'O!wr&!uE+p+02@!x',!u\,!yA,!tI6!%r0'!%q~'P!%p&-!$[=%!$Z#'!tp$>YQ!%ql-!sJ$O!uh-!{'$9!%pM3!s{0!tT'A9O3SA:!v=2!$`7,!%s~2!u6,FO2!u%;:>Q!tO6!t5,SA;!x&,A!%q~&!si+O!to-!uc2O!uc+O!uc+O3SA<O2!vD-7O!$dL&O!w_%8!w~4!%rZ-OO1QA<O3SA=eQA=!%q~%A:!%rL1TO!%SM&>!%rv&!%:b,O2SA>!sX%Q>X!zn,!u83Q!u8+Q!u8-!t161!%9y5!sL-O2O!#FV&!%sR$>X!%9i/!{1,!tP3R!tP+!#Oi+f1O4O1Q!%sg8!t$+V!tL%!t$<S!t$+S!t$,2!t$$1!%W9%!#4n$!u=$!#5m&5Q?rQ1Gf4!#P^0!t4+fJ!#P^,!'+9$Gf3Q!#P>$g02[8!#6>+!s7%XSA!$lI&4!#3>-@Q1EQA!%,:$!sH+5!sH/A!sH$AO!%^3,!ut+!s'$YO2SAB!uw;X!uw+X!}B-!%^j&>XQ!sa-ACf7O4SAD!,G7%!#=m$9!w70Z!sq%!w7<W!t>+W!w7,6O4!#6:'!%@R5A!$:|+1!$AE/!tD+\!tI$O2SAE!tG;Y!tG+Y!u_-F!u_-!sa,AFf8O!,Gx$!xz$!#?e/9!$8X+f6!wP/G!#6-4A4!{W9]!wd$O2SAH!t~;Z!t~+Z!t~-I!{]I^!v3$O2SAJ!t-;[!t-+[!t--K!{c1!yi5`!t,$O2SAL!t$;]!t$+]!t$-M!w0-!sa,AMf4O4SAN!yi>_!sq%2SAO!tA;\!tA+\!tA-Pf3!yoBN!yoCa!tO$O2SAQ!tJ;^!tJ+^!tJ-R!ue-!sa,ARf5!yo?pB113N!s+$!$W3$!,V;3!z-'!#K_$!z$'C!#6Z6!{70!s_+!yT@!zM-AI!sY0!#5d&[!y&0!wX-AP!uh-!s=0!sm+SAS!xU8!zc-AK!sU/!%Su?AS!x'=!yx0!z7:!uU/!wV;Q4SQ2^QATQ2^!v}/f0!vd/i3T1cpB013TSAUf1QAKg03A[!uO1O!'h3+!wi%AK!wQ0!#9_$>ZQ!#Fr2!#Fh$2!';X$O!#9d$3Np!%KC,f7f0f3f5f4O!0|J$!1Z+'AG!'13%!#cc0!$5=$AV!#b6+YO!$$`6YO1O1SAWO1SAXO2SAYO2SAZO2Q15Q!se9!#]=-!2Di+2SA[Q:_QAVQAZ!s`:!#cW6!tO&\O1SA!~a$^!#cW$AVQAV!#cW%AVO!#cW&!s=$!#cWKYO1!s0/!#cW,!#8q$AYQA^!#cWkAXQA]!#cWQAWQA\!#cWO!u@$N!uJ2!wS-!#cW+WO4QA[!#cW/!#9`%!#cW3!s>&!zz$!xN/!s>$SA_!s5-!#cW2!2@r%!sd'A_!#3P$!#cW2!#9z%!#cW0!#7r$!#cW1]!#5S'!#b]0!%X6%!#Z+;!sL%_!#cWM_O!#]h:!#b0$^!tm2M!s[+!#cW5`!tmC!sL$a!#cWM!$<i$A!-Od\!3x4&!$9L1!sC%!#ad%!#cx;!3p8'!#^=A!sT%!$:B$Aa!#^=Fa!w;:!#b|'hO1!#`c0!u81!sJ$!1q}'!$:i$O!#dL9!#uu/O!#dLIk!s[+!1rM$Ab!uMGbO!#dL>j!yb1!t,-!#dL5!#b'%c!t{?!sO$m!#dOMm!{T6!$?|@n!yV9!sC%o!yV<!sF$30!yVJ!sT%!,jy$Ad!w/GdO!#dm6!s%%!'lpS!'kL9?pO6!$#`B!#de,!$%8D;!'lCS!uL,A8!1:$-Q!4uS'!#DC$6iQ=;!w'/!v9-!'V=2!}c%!/\y'31O1fMfFfIfQO!#e6$!#~S~!#~SKf7!#Ah%!#_3,!#N$4!#B[/!#MMB!#F0/!#Lr1!3nW&!-+f+3SAeO!#M46bp+02`O2SAf!sv+!#JM1_!#JM'!2QA&O3SAg!#E{,!sa,Agf5O4SAh!#G]8!#Jv/4!#LYA!2'^'Q!#LY9cp+02aO2SAi!u2;`!u2+`!u2-j!u2-!sa,Aj!#U,$!#LY>2d!#L_EFO2SAkQ4^O!#LP4!#Ku0F!xRB!#K,0F!xS7!t@$!xT,l!&Pa$!-Ez'!#R\$!un&mQ2^!#L|0!x$/!v3%f1!x%4!&5+$!wn:!3cv$!wm9!v{0!t,&2!w#?013T!#L0%!#Lk4FO4SAnQAUf2QAmg035aSAo!sL4!#J[5!$WI$Ap!#I:+^O!#J[6^!#I2$qO1SArO2SAsO2SA!&DB%!se9!#DA-!4I:,SAuQ:_QApQAt!s`:!#J[6!tO&vO1SAwO2SAx!#J[%!s%$!#J[%pO!#J['pQAp!#J[K^!#J['^!#J[1!#DF$AsQAx!#J[lrQAw!#J[RqQAv!#J[O^!#J['^!#J[1!wS%!#J[+\O4QAu!#J[/!#4}%!#J[3!s>&!#J[3!$]O$Ay!s5-!#J[2_O!#J[0y!#J[8!$H2$AzQ!#J^1!2KV$!#J^1!2F8%!#J^3!2Jv%!#?u;!sL%d!#J^M!$H9$A{!#Ja=!$Gj1!s;%dO!#Ja8e!tpC!sL$f!#JaM!$'d%|!#Ja[!#H'&!#Ja7!$Gl$A}O!#Jd<!#Gg%~O!#JgJ!#Fy$B!$/aFB0O2SB1!#Jj@m!#@z&!#F~&!#Jj5!0\;+!'0~$B!#Jm;!/wk+!/vG$B3O!#JpF3!/rY'!#G=$SB!'?yFB4O2SB5!#Js=!/@H1!t0-!#Js4!#H1$!#JpB32!#JpL3!,DW$B6!#JsN33O!#Js<3!,5K$B7O!#Jv<!,/U$B8O!#JyJ!+f@$B9!w8G9O2SB!+OP2!$cqB!1t%W!%f=0O6!$d&;Al!#Is'f!$d3%SB!$HO$!$d6~!$d6@5SB<!#cs2m!#cs2!#?|%!#FC-Q1FO4Q2^!#C@-!#cP$FO!,AT%3Tf2!#kb/!#Bk$B=QAo!ss4!#@K5!#9l$B>!#?&+_!#@K7_O1O1SB?O1SB@O2SBAO2SBB!#:?$!se9Ay!#@<%BCQ:_QB>QBB!sQ:!#@<6!t@&DO1SBEO2SBF!#@<$B>QB>!#@<%B>!#@<'!s=$!#@<K_!#@<'_!#@<1!#=5$BAQBF!#@<kB@QBE!#@<QB?QBD!#@<O!2r^'!uJ/!vi+!#@<-]O4QBC!#@</!#L/%!#@<3!s>&!#?V$z!s;-!#@&2`!#@&1!-#P9!#`4$BGQ!#@&1!$t81!s;%!$t8-!#>v/!#?s8e!#?sM!$s~$BH!#?s=dO!#?s5e!ta/|!#?dCg!#?dM!#aK$B!0~ePA}!tr/A!+Jr+!#>$/!#?%>m!tE%J!#8?FJO!#`C8B!#:A/B3!tT,5!#>-F1O1!#]o/BK!t[GKO!#ax=!#=n%!#>'11!x+-!#<w/!#=t83!#=tM!#=?%!t^0!#=q4B7!vG0!&tf+B:!#=6I!+0A$BL!v@GL!t`4!#;Q~!#;QHO6!#W-/B!%GH&!'$;'!%=s3aO3SBM!sV$!&qX&c!s[$!'$Q,BN!sd'gQ!s2,!#;B%1>Q1!%pE/!#<2&!%Po-@CO!$bG$!sx%!#;q5!#Mm$BO!#:_+`!#;q7`!#:W$PO1SBQO2SBRO2SBS!#;q%!se8Az!#;q&TQ:_QBOQBS!sQ:!#;q6!t@&UO1SBVO2SBW!#;q%OQBO!#;q&O!#;q+OQBO!#;qK`!#;q'`!#;q1!#8j$BRQBW!#;qlQQBV!#;qRPQBU!#;qO!3#l'!uJ/!#;6+!#;q,^O4QBT!#;q/!2w}%!#;q3!s>&!{@$BG!s;-!#;q2a!#;q0BG!#;q8!$W}$BXQ!#;q1!#S'2!s;$!#S'-!#:t/!#;q8f!#;qM!#Rt$BY!#6k7@E!tZ/!s4$!tS%@!+q|>@E!tL@@!1<i=!#;m$!#=,2h!uu-!#<B-!%1/$BZ!#=?Cj!#=?Mj!#895!#=<@BJ!#Uk:!#SI%[O!#Uk<!#SB%\O2SB]!#=kH!#S>&^!#8tF^!#=k:K!#UU63!0D?'!#R/&_O!#UU833!sP+3!sP%`O2SBa!#>PF!,KQ'!#RB&!#yJFB!#yJ?!tS%!#>P24!yO4!#S>/!#yJC36!#>bM6!yO7\!-?Y%SB!0uN+f!2Nq1f!2N^4B!0uM/f!/m13SB!0uE5fC!tN3SBg!x]'L!#Ve:8!v&%hO!#Ve<!+F|$BiO2SBjO!#@XH!&W\$Bk!xHGk!vV4!%;X_!/+</;!'fO$@sO3Q22!$|_-!#Vb9!#?3'1!$>~/!$zH&f!%<'~!%<'9i3!2#9&7!$Z`$Ui3!2#9&7!$Zx$!t@$!#y529!#9_%fU!'4o-!30:$Q1gO3eQBMfV!1OT$2`QBMp+02`O2Q@mO2SBlfb!s_6BlO3f`Q!#Vo7!#Og%m!#@j+a!#A|7!-\m$BnO1SBoO2SBpO2SBq!#A|%!se8BG!#A|&rQ:_QBmQBq!sQ:!#A|6!t@&sO1SBtO2SBu!#A|%mQBm!#A|&m!#A|+mQBm!#A|Ka!#A|'a!#A|1!#>u$BpQBu!#A|loQBt!#A|RnQBs!#A|Oa!#A|'a!#A|1!$qv$!#A|+_O4QBr!#A|/!#n6%!#A|3!s>&!#AP$X!s;-!#A|2b!#A|1X!#A|8!#VB%!#Ay0!#U12!s;$!#U1-!#@|/!#Ay8g!#AyMg!#8G:!#n7-!#@b2gO!#@b8!%KD$Bv!#@bCi!tpB!#AM/!#@SE0!#Qr/J!tk2B!+|+@B\!tZA!-ZR8B4!tB0!1W]2B!%NA@B!%N/@Ba!#>l=2O!#>l53O!#>l84O!#mCF5!wVC!,?@2!#V>59!v-0!2-$2Bh!v-Ai!tNA!-X}1p!&/D5!#<d2!&<s,7sf2Q5\!&=3$!&<n&!$vTCw!#l|W!$vQ-!%<<_!-QO%!&9q'Bw!su+=:!$98$!t+A!&]5d!tN/!t<D!'ue`!-MZ$!&^KK!${997w!-SQ$!sd+|!w>[!&@p+=:!-Mk0!&8G_!zv54^Q9HQ>!'rJ/Q7|!%>N%@tQ!&VH$!&6t%Ak!|d%f6!|]3!s+>!&5ZCf!,Dl$!#GV&!+K2%Mp!#`c$!#Nw%7O!%>i%3!1JF'3!/Pr+!#H;,f6fxfYp+01Wp+01Zp+02GO<!vD$!$?<~!$?<E!'RN3!$;Q$!#tH%xO!'RO0BxO1SB!'DH+!u`-!#=S%2m!sK&!'OU/Bz!#5K&!'@a$!$u|'aO1QA!-;=$!'1K'AiQ!sd$!t6%!',f>dp+02b!tz&{O1SB|O2SB}O!$9:4!sW%e!tw$!$=J%!s90!sj%~O1SC0!'A#>!t%%!vN$B{!v</B|!ug+@\!u}${O1SC1!u}/C1QB}!uu/b!yD+!#>D$!3Ss'Q!'4Q1!u`%O2Q!sw$!t:%!v89!u:%2O2SC3!u~<f!sz$!u~0!s9&!u~$C4O1SC!'FW?!tq+!$D1-!sj%O2SC!tB,!$A}1cO!$A}&!#Cs%FO3!v9$5!$>i/C2!uX=!tl%7O2SC8O!u_$9!u[2!t_+g!xP$O!$qH;d!t\+d!t\0!v4+!sg%!v4&!-1_$2SC;O!$p#82d!wE$!%-Z+C!$H|%!'Nu-C7!'Su8!u'+h!vi$!u'=e!u'+e!u'9!sg%!u'&<O1SC=!$Gi2C:O1SC>!w'>!s^$!+'@%!v};i!vA$O2SC@!t{;f!t{+f!t{+SC!'Yv0!sm%!sA&BO1SCC!$C_:SCD!$t/&QC>!uq%!$k^1!tZ-!t6%CC!yq1?!ul>!tL$EO2SCF!uo?j!w,$O2SCG!uo;g!uo+g!wl9!sj%!ul&HO1SCI!ul=J!'Uh&p!'Ub8C>!'Ub2CJ!'Ub^!}6%!#4|$]QC!'TK+2QQC0QC3!#4t-c!#4t1c!#4t:!#6j$O2!sw%!~B'!}u4!}10C;!#41@!t~&!'Sb+@oQC5!t~05QC8!t~/d!t~2d!t~5C6!sk%C!'[P:C>!|%8!}702QQC=!#6C>Q!{4%!u8%?O!#<D6!3Re$CC!uG0CQCF!uG/gO1QBI!u82@!s\%C!'Qa=!z5%KO2SCL!uC<k!tU$!zy0!s9&!zy%!1Yu$!'UxB!uJ/!$a#$CI!uJ0IQCL!uJ/hO1QBv!uJ2G!s\%CK!uJ>MO1SCN!wd>l!tR$!uG0!s9&!uG%OO1SCP!uJ=Q!#7Y4!sf%O!#7Y;i!~k+i!~k0CP!#4I0N!uN>O!zd,!#4C8m!wa$O2SC!$}F;j!tV+j!#4C8!sj%!v#&RO1SCS!%+7>6QAcQCP!x70S!u&-!sh$T!u'$!xG+k!}42k!}46QQCSO2QCTO!#D0An!wD$!t~&UO1SCVO2SCW!xk<o!u\$!uj0!s9&!sj%!'PE=!u\/2mQ!t=%YQCW!uT/l!uT2l!#5b:!u0%O2QCYO2QCV!xh>XO1SCZ!{8=30!sw$!uK/!s9'!uK%[O1SC\!uN;!{65!sd&!{6=m!y^+m!{61\!{61Z!uL>!4>W$C]!{9>31!wf$O2SC^!tY;n!tY+n!{98!sj&!v$&_O1SC`!{9A!u>$QC]!xE/n!xE2n!zs6^QC`O2!uR$!$UN%!zx>32!w-$!te&aO1SCb!xP>3!u@$!uN0!s9&!sg%c!zu=!z72!tG&!#Ni$C!#iG$Cb!wn>cO1SCd!tj>4!s|$!tj0!s9&!tj%eO1SCf!tm9!z:6!sb%O2SCg!xb:!63'$Op!$83+!z='f!z=1d!uM>!td$hO!#6P>35!w-$!{m<32!tV+2!z:9!sg%!s>$!wg&!z49!yX&gQCfO2QCh!ySC6!vG$!v~&iO1!wd>7!tV$!td0!s9&!sd%jO1SCk!wd:!%CG,36O!$6\&;RQCk!#E-%!'/u,fiO6Q16Q@v!yq$!#;0$!'Y~'!vs+8!ss%!vs<5!vs+5!vs9!sg%!u5&l!$h20SCm!xL$!uL$n!xm>!#7>'SCo!xm;!um$7O2SCp!t{;6!t{+6!t{+SCq!t~0!sm%!xs&SCr!#PR$sO4SCt!w83g03XJQCn!}e,!ws%O2!w9$QCmQ1>QCoQ<RQ2^QCt!t21CsO3SCuQAoQ!u&-CqQCs!#x,4!$?E%Cv!#vs'3!-3c7!sN$1SCwO1SCxO2SCyO2SC!#[#%!se9!#r4,!t5%!w3'{Q:_QCvQCz!s`:!#x<5!tO'|O1SC}O2SC~!#x<$CvQCv!#x<%CvO!#x<&!s=$!#x<J3!-3r'3!-3r1!u/%QCyQC~!#x<kCxQC}!#x<QCwQC|!#x<N!#c&1!#x<,3!-3r2uO4QC{!#x<-!$+q$!#x<4!s>'!$iC2!$,I%D0!s5-!#xN138O!#xN/D!#;>$O2!#xN03!-4+63!-4+63!-4+-!~3&!s>$!-bn2!#x]73!-4;M3=!sx2!#x]13<!tm2M!s[+Q!#x]33>!tmC!sL$!-4VM3?!tm7!+~n3!#9/'Bp+03@!#4:%!u-0!sH'Cp+03A!sH,!u;0!sK'D!sr$!sK+!uH?!sY'E!t'$!#5\&D!uXGD!uQ6!$kY>3!%RJ%!$<l73!/Pu%!uG0!sF/!'}M'!uB<!sT/!0Dl$D!%nSFD2!yW:!$;H'!/5S'3H!u87!sJ$!&ea'3I!u?:!sM$!&eN'3J!uFH!s[$!,yd'3!,yd$D3!uMG3!uM;!tM,!#}&2K!yi4!s>%L!y\B!sL%M!$<mMM!{~6BdQBeQBfQ!$;N'!$:A-N!yS9!sC%O!yS<!sF%P!ySJ!sT%!&cz$D!$oPFD!,0K3!'-L<!s%15!3cD7`O2!s71_!&;M%O!21fB!s+:>;f:!'<},:!s=&!,%c$9O2!sD/!sF-><!sQ2:!sQ3O4f2Q>:!'^+:!sa-8!sa1!s2<3!'>i}r!#|1A!3d>'BQ:9O1SD!#F[$5_!,$K+!';KY!0c,$!'>~,sO!+x,\BwQ5t!$',a=JQ!3V7O!$+mD!v\+!,,{%D6!&@vJ!$t-UD6!/X`/!%@;D!xgGkO2SD7!';tO!xcC!srl!,,l->>O2!szg!ub&!,3''!$SM$!t#I9q!z{Z!u\A1Q22!,2H,!|bG!,$&+!$1@`hQ!,1m-!3j:&!v0M!3^#,!{8W9t!$|@1O8!s$;!$1A\3!s>$3Ci3W4__x8!s4$Wi3X4__x9!s4$Xi3Y5__x!3\d$3Y!sc$!'CA0!#:zI!'AQ$:!#Jm$f9f4!#K8+f4Q1F!3[r$!s9%9H!-qC$6Q1Cf!#=Z'!3Z9$!se$<!#Va$!%I~+!s<$;!#SE&!&/z':!s8/6Q1F!,$A$!sB$>f?!s<$f=!3];'!#VR'f!-4h$f!6[8&SD8!sP%>O2QD8!$j>&Q!s8&!t3,!-7p?!s+_!,$[M3W!s+$X!s+$Y!sJ$!'Cg/f0Q1GfI!#J?2Qp+03!,x\%D9O1SD:!wV%!vL$E!w8%!#Pk-OO1O2fEQD:!&+M'3!&+M'!sD%!s<&!+yy'!sF1!#FI%!'AS'3QO1fIQ2mQD9O1fFfHfJfXf_fop+0!sR$1!ts$@fqp+01op!'[{%2_!'<\~!'<\?!t$$!$Tj6O5SD;!3+B$2^Q2pQCpQCrf1O3QCtO3ei3Z2Hj!|c$Z!|W$9f2O5Q!#[p$!%HR$CuQ2^!zS-Q3o!$#7,Tf3!+7W$QCtQD;O6!sr/O!-$0$K!s:$H!s+$!+9\C!sL$!+9UC!sL$K!sLH!+9G]!u4$!+9B%!s2$N!s+$OQAnQB<!ub%2d!t4$!%m008f0f4f6f5f1O:i3[3Hi!ss%[!sY%f0O1i3\1s!u~$13\!tF%!3V<-3!xr%e!t+5!s+$1!&+n$QA!$to+A9!&+N'SO!+:c,P!&-Z,Yp!&2?'!$[H$Pi3]4Hh1v!s4$]i3^6Hhuff!t}%!28m$mi3_4Hlo!,~s$_!vn'1!,#Q9i3`3Hnx!sS$`!wC2!1VW8j!sLCi3a2H!w/%a!sRC!+<Y0!#r?$!'A?2!#]6%!s8'!~j%!+3q%8!#8N'!sh/>!sh+@!sh4!,^5+>!#Q\$5Q!+kY%R!s;1!sv%!'A\+!'Dk&>!0PU&!'Dk;!s]-O2O1SD!4{G%D<!td-!#dY%O2Q!'Ay8!sO$B!u54C!u5+A!u5-?@!u5&A!u57A!u5/AO1Q?@!u5?A!s],!u5%!#<F%D=!tR,!u5-!tl/D!tl+B!tl-!#T_,!0E'%D!'Bg,!t~5B!t~/BO1QD!4wq>2B!s],!t~%!4wq%D?!tB/!w3'?f!24D,F!t~+D!x{/k!tl&E!tl7E!tl/EO1Q9k!tl?E!s],!tl%!6lL%D@!tR&G!tl-4[!'AQ+!'Cy+!/gJ$!$eN4!1:g$DAQ!$d<'FO!$eN6FO1O1SDBO1SDCO2SDDO2SDE!uQ%!se9!$_U-!#^p'O2SDFQ:_QDAQDE!s`:!$e]6!tO&GO1SDHO2SDI!#lG$DAQDA!#lG%DAO!#lG&!s=$!$e]KF!#lG&!s0%!$e],!,eY$DDQDI!#lGkDCQDH!#lGQDBQDG!$e]O!zV,F!#lG0!wS&!#lG+DO4QDF!$e]/!-qn%!$e]3!s>&!#lG2!1%X%DJ!s5-!$eo2!1/e%!#lG'J!#lG7!/o3&!$eo0!1-t$!$eo1!/rM%!#lG2!'J^&!#FG-!#lG42L!$e~M!#bR2!#lG1!+@O2!s;%L!tm5!s>$M!tmC!sL$N!%#_MN!tm7!%V[K!'_2&!#j$6!'&M%!#j$;!'^e+!uE<!sT/!&l[$D!%<uFD!%<u;!%U\&!5\&'!&f/$!u8/>UO!#ij8!&DI$9!s0&O!#ijH2X!s[+!5Sx$D!%;lFDLO!#ij=!&g+2!t,-Q!#ij32!&g+B!sL%Z!#ijL!&g+7!%y}@[!y=9!sC%\!y=<!sF%]!y=J!sT%!%ip$D!0`xFDMO2SDN!#im9!'qG>!,md5!s/%OQ7p!#iZJ!+Gb-!+#o%!s6'>:!+#V0!$ivP!+#dp!,g,+!$:W$!,k=-O7Q!+GUF!t-@!+G3$!#bAK?p!#]\C!uu9!+G6~!+G6-!#aTE!vq%D5!#`#+!+Gh&!+&qGF!sHD!+EQe!,bR-s!#`Ml!'|1I!};G?qQAe!#[0%!#]e-?uQ;:Q?vQ?wQ?vfC!#3=-!s+J!'yrg!,^Z-2!'vS&!7CZ$!#4W,O!#8v%!5DB'!'vS'!7Cc'!s3+R!#6,'SDP!'vS=]!'vS$\O2SD!0}N,^O!'tx&!sj&RO2!#8#/!ta&SO2SD!,[h2\O1QDPQD!,[h2DRQDNO2QDQO2Q2vQDO!'ve%!#7}'!'ve&!7C|%DS!'ve5^O1!tk1!x>+!'ve3^!v`1!s$3!#MA&!1q/&\!ui1U!vf0!'vy,!s@%M!s@4!u1+DS!'vy4!s{$!'vy'!5Yu'!xT%!t|5fDfPfQp+01ofGf{f~p+01lOD!|K$!'LG~!'LGG!}1$!1H_$!2lDG!#YSH!0~A8i3b6Hlen1'!tL$bi3c3HR!t_%ci3d5Hhal!/UL$di3e4Hm!8+:$3e!#aH1!,\iMi3f4Hinc!t3$!&m3$fi3g7!068%!s7$gi3h4Hptr!s4$hi3i3Hp!sX%ii3j6Hcurr!v\%j!s+$=i3k6Hmass!s<%ki3l5Hcn!-e5%li3m4!s4+mi3n6Hphas!#`7$ni3o4Hcov!s4$!26hD3p4Hpos!sT$!26i'1!sT<q4Hcnt!sT$q!sTEr5HwinU!sU$r!tYEs!sU$L!sU$s!yEHS!s{Et4Hlen!sT$t!sT=i3u7Hrootm!#am$ui3v5Hc!vt'v!#bQDw6Hupper!sV$w!tfEx5Hwor!u=%x!sUEy!xp$!s5$3y!sUEz5Hlen!xE%z!sUE{6Hcode!sV%{!sVE|3Hn!vr%|!sSE}4Hmx!+{J$}!sTE~5Hmx!+{y%~!sUD403H!wy%40!sSE15Hmas!w:$41!sUE25!y%$!sU$2!yR>433Hph!sM$3i445Hused!s5$4!t3E55Hdo!4Bp$45!t3?65Hinv2pB2146i475Hctx!s5%7i483Hcp!s3$8i492He!s2$9i4:2Hc!s2$:i4;2Hb!s2$!%dM$Ai4<5Hmxeq!tL$!56c$<!tR+!{Q62!u%$=5HtblF!sp$=i4>6Hnext1!sk$>i4?6Hdro!4Z}$4?!su?!ux%@!zj$!sU%@!sUEA3Hh!sS%A!sSEB4Htbl!sT$B!sT'1!uO9wi4C5Hr256!uO$Ci4D5Hstep!sd$Di4E4Hsub!s4$Ei4F5Hleaf!s5$Fi4G4Hinv!s4$Gi4H4Hct!zU%Hi4I3s!v<&Ii4J2s!yh%Ji4K4!~2'4!#tQ$To").
Qed.

Lemma sub_loop : forall n c cnt0 st st1,
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> CtxLeafOk c -> SubSt c cnt0 st ->
  it_loop n c st = Some (ItBreak st1) -> SubPD (it_finish st1) (x_root c).
Proof.
  induction n as [|k IH]; intros c cnt0 st st1 Hctx Hinv Hleaf Hsub Hloop;
    cbn [it_loop] in Hloop; [discriminate Hloop|].
  destruct (it_step c st) as [st'|st'|t] eqn:Hs.
  - apply (IH c cnt0 st' st1 Hctx (cov_step_cont c cnt0 st st' Hctx Hinv Hs) Hleaf
             (sub_step_cont c cnt0 st st' Hctx Hinv Hleaf Hsub Hs) Hloop).
  - injection Hloop as <-. apply (sub_step_break c cnt0 st _ Hctx Hinv Hleaf Hsub Hs).
  - discriminate Hloop.
Qed.

Lemma sub_pre : forall ty lens codes root0 t0 c st,
  0 <= codes -> (forall i, 0 <= i < codes -> 0 <= lens i <= 15) -> 1 <= root0 <= 15 ->
  it_pre ty lens codes root0 t0 = PreGo c st -> SubSt c (sw_cnt lens codes) st.
Proof.
  intros ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre.
  destruct (cov_pre ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre) as [Hctx Hinv].
  destruct (it_pre_go_ctx ty lens codes root0 t0 c st Hpre) as (_ & _ & _ & _ & _ & Hused & Hcurr & Hnext & Hdrop).
  destruct (it_pre_go_start ty lens codes root0 t0 c st Hpre) as [Hh Hnx].
  destruct Hctx as (Hroot & _).
  destruct Hinv as (Hlen & Hhuff & _ & _ & _ & Hpos & _ & Hphase).
  assert (Hp0 : Pos (it_mass 15%nat 1 (sw_cnt lens codes)) st = 0).
  { rewrite Hpos, Hh, zrev_zero. ring. }
  split; [| split].
  - intros i Hi Hu. exfalso. rewrite Hp0 in Hu. exact (unit_not_done_zero (x_root c) i ltac:(lia) Hu).
  - rewrite Hnext, Hcurr, Hused, shiftl1 by lia. ring.
  - left.
    destruct Hphase as [(_ & _ & _ & _ & Hlr) | (_ & _ & Hnx2 & _)].
    + split; [exact Hlr | rewrite Hused, shiftl1 by lia; reflexivity].
    + exfalso. rewrite Hnext in Hnx2. pose proof (pow2_pos_z (x_root c) ltac:(lia)). lia.
Qed.

(** THE SUB HALF: SubPD for every accepted inflate_table call under the it_wf type/codes premise *)
Theorem it_subpd_wf : forall ty lens codes root0 t0 out,
  0 <= codes -> (forall i, 0 <= i < codes -> 0 <= lens i <= 15) -> 1 <= root0 <= 15 ->
  ITWF ty codes -> it_model ty lens codes root0 t0 = Some out -> o_ret out = 0 ->
  SubPD (o_tbl out) (o_bits out).
Proof.
  intros ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hwf Hmodel Hret.
  unfold it_model in Hmodel.
  destruct (it_pre ty lens codes root0 t0) as [ | temp | | c st] eqn:Hpre.
  - injection Hmodel as <-. cbn in Hret. lia.
  - rewrite (it_pre_empty_shape ty lens codes root0 t0 temp Hpre) in Hmodel.
    injection Hmodel as <-. cbn [o_tbl o_bits].
    intros i Hi H240 Hnz. exfalso. change (2 ^ 1) with 2 in Hi.
    assert (Hop : c_op (tset (tset t0 0 (mkCodeT 64 1 0)) 1 (mkCodeT 64 1 0) i) = 64).
    { destruct (Z.eq_dec i 1) as [->|H1]; [rewrite tset_same; reflexivity |].
      rewrite tset_other by lia. assert (Hi0 : i = 0) by lia. rewrite Hi0, tset_same. reflexivity. }
    rewrite Hop in H240. vm_compute in H240. discriminate H240.
  - injection Hmodel as <-. cbn in Hret. lia.
  - destruct (cov_pre ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre) as [Hctx Hinv].
    pose proof (sub_pre ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre) as Hsub.
    pose proof (ctx_leaf_of_wf ty lens codes root0 t0 c st Hcodes Hwf Hpre) as Hleaf.
    destruct (it_loop (S (Z.to_nat codes)) c st) as [[st'|st'|tt]|] eqn:Hloop;
      try discriminate Hmodel; injection Hmodel as <-; try (cbn in Hret; lia).
    cbn [o_tbl o_bits].
    apply (sub_loop (S (Z.to_nat codes)) c (sw_cnt lens codes) st st' Hctx Hinv Hleaf Hsub Hloop).
Qed.

(** TblPD of an it_model output under the it_wf type/codes premise, CLOSED (root half + sub half) *)
Theorem it_tblpd_wf : forall ty lens codes root0 t0 out,
  0 <= codes -> (forall i, 0 <= i < codes -> 0 <= lens i <= 15) -> 1 <= root0 <= 15 ->
  ITWF ty codes -> it_model ty lens codes root0 t0 = Some out -> o_ret out = 0 ->
  TblPD (o_tbl out) (o_bits out).
Proof.
  intros ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hwf Hm Hret.
  destruct (it_tblpd_root ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hm Hret) as (H0 & HR & Hw).
  split; [exact H0 | split; [exact HR | split; [exact Hw |]]].
  exact (it_subpd_wf ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hwf Hm Hret).
Qed.
