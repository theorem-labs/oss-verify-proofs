(*                        for        (           ,    ,    ; piece                ): D17b/DU/Tr2/Sp/P_fr_lib.v = the UBSan (DU)
   twin of the ONE r2 plain copy,           's w2                           (md5         ), itself the 11-15                      
   over the r2 vocabulary. Same lemma names, same Section variables, same proofs except where the UBSan frame differs.
   Vocabulary: D17b/DU/Tr2/{PSpFrame 8dcce352, ArmStmtP 57331415, PSpInv f2b27880} (r2 UBSan frame 1312: scratch [SPF, +48),
   [SPF+64, +96), [SPF+144, +152); PCONSTS = band C @48 (16 B), band A @96 (48 B), band B @152 (112 B); line @264 (240); V @504;
   locals @1152 (56); saves @1208 (104); no op spill word), the D17b/DU image modules (AddrU, DUImg, RMallocRep, RMallocTree,
   RMalloc_iface, StdioFiles, RDriver_iface, RMalloc_ifaceP) and D17b/DU/Sp/USpPres in place of the DP ones.
   Every frame literal is a DU Tr2/PSpFrame name. Changed statements (all others are the DP r2 text word for word):
   - presP_of_munch: wbelow W (ac_lo F) (ac_sp F + P_TR_FRAME)            (DP r2: ac_sp F + 1328)
   - presP_of_munch2: snd iv <= ac_sp F + P_TR_FRAME                       (DP r2: 1328)
   - spriv_frame: disjoint_from W (ac_sp F) P_V_OFF -> disjoint_from W (ac_sp F + P_LOCALS_OFF) (P_TR_FRAME - P_LOCALS_OFF)
                                                                           (DP r2: 520; 1168, 160)
   - spriv_presP, spriv_presP_none: ac_sp F + P_TR_FRAME <= 2^64           (DP r2: 1328)
   - minv_reframe: wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF)             (DP r2: 1168); it proves the DU site
                                        (           , md5         ) by exact (Chk_DU_P_fr_lib.v).
   -                , stdout_file_frame, stdout_ptr_cells_frame, prelro_cells0_frame: AddrU.img_hi <= lo (DP: AddrP.img_hi).
   Proofs rewritten for the UBSan spriv / pscratch (7 / 5 pieces): spriv_band, spriv_frame, spriv_presP, spriv_presP_none,
   spriv_pscratch. hn_line_recast is kept (a pure cell lemma; the UBSan frame has no hn word).
   RULING     size gate (no sentence over 2 s), proof text only: vm_rel_wf's one sentence is cut into sentences and the
   rewritten field equations are cleared before lia;                's last [cbn; lia] names the 4096-byte size by change.
              C1 (DP pactx_ok gains a 7th conjunct; the DP copy is now         , its l.486 pattern only) does not apply here:
   the DU pactx_ok keeps 6 conjuncts (C1 is plain only). C2 (DU PTARGET_RUN_STACK) touches no name used here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_fr_lib () := KReplay.lz_vm "#$2tI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!v7a7VmCells3vmc!v5Y!sp'5VmRep6vm_relI!sod5vm_wf00!y&,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!ya?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!wOW4!{O$Prelim7zlengthC!|Bg_prog!spf5d_cf!so`!zl'8mv_arena!y482eq!yN49Datatypes3nat00C!sE;6!vW%I45stdpp9bitvector;definitions2bv00!xz>N02!u]g:mv_scratchK!uE@2!sEA1!t[g7mv!xwd!sr';!sr&_len!svg5mv_pc!zaf4d!snb!t`'9mv_op_off!tdf8d!srf!th'<mv_frame_end!vQife!tgg6mv!~~k:!sq%!yuk:mv_repeats!vOf9d!ssg!#5a-ters!wI`!#<a$2zb!uUf7d!t^e!#3--step_max!tif:d!sth!~B/budget!~Bi!sre!y'/steps!x>i!sqd!#9:-n_ok!tef6d!spd!y|/n_liberr!y|i!stg!y|/n_skip!y|i!sre!th'=mv_saw!vXm<d!svj!#7_-last_r!#>[f9d!ssg!}Z/n_chk!}Zi!sqd!z-1fail!z-k!src!th/failed!thi!sre!{p/alloc_ba!#;@`!{p,!svi!tp'<mv_out_byte!#8df;d!sui!tn'>!tn&writt!#C<`!tp&=d!swk!z>/diges!#>-i!sre!th'6mv_rn!#TRi!sob!#>&-liv!{tg6d!spd!#]4%hs_re!#5/f3d_h!vDg4mv!soi7mv_bi!#Kgg6d!spd!#;'/!tej7d!sq%!#cuf6vmc!#b=15Lists7ListDef6Forall!#[+>!#`=+1!#\u8or00I:!t{U6Common3Dsl8Dsl!wZ%handle00C!swl_kind!suk3h_!#7[f9d_sched32!ssi!#<3$n!#3@d=!#3@$_!#aT&!#_U94prod00K!zan1C!ys78eq_ind_!#GMg4zu64!#in;6of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB5mkrel!uI87iff_sym!tW34Znat5Nat2Z7inj_iffK!#fu:1!sc>9is_nonneg!#d\;4list01I!u:5:ZM!uE,!t$$!w2$!#h6=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#j^<!ur%1!sF<6option02!tZI5!tZE7!vfF5!x9<8B!sJ&C!{&@CZ!sT$Checker_sou!xn?boo!#;P/!sF81!t@A=!t@0C!{^<4find!}WB!w37!}W;!w_E5Psatz06!sOK!tLO1!~]@3!sD@1!#8%i32!x$B!#tZg4zi3!#|F<>pow_po!#7#&!#Af74True!#}l=:pow!sf9!uG,:comparison!sp>7!sL%e!x`K4!}l>3Pol!~~/!#~V53!~0F6!#3FH!#6cF3!#<L76!#>o$!#IKgNHANDLESC=!ssU4D17b2DU3Tr22Sp8P_fr_lib5FrLib9!#BE%w!#uAg4h_wf".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** footprints inside [lo, hi): every transport below keys on this *)
Definition wbelow (W : list (Z * Z)) (lo hi : Z) : Prop := Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W.

Lemma wbelow_disjoint : forall W lo hi A n, wbelow W lo hi -> (A + n <= lo \/ hi <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi A n HW HA. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wbelow_outside : forall W lo hi x, wbelow W lo hi -> (x < lo \/ hi <= x) -> outside W x.
Proof.
  intros W lo hi x HW Hx. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wbelow_app : forall W1 W2 lo hi, wbelow W1 lo hi -> wbelow W2 lo hi -> wbelow (W1 ++ W2) lo hi.
Proof. intros. apply Forall_app. split; assumption. Qed.

Lemma wbelow_weaken : forall W lo hi lo' hi', wbelow W lo hi -> lo' <= lo -> hi <= hi' -> wbelow W lo' hi'.
Proof. intros W lo hi lo' hi' HW H1 H2. eapply Forall_impl; [| exact HW]. intros [l h] [F1 F2]; cbn in *; lia. Qed.

(** a sub-range of a disjoint range is disjoint *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(** some bytes sit at every writable stack range: a [stk]-like fact turned into a junk chunk *)
Lemma rw_cells_rejunk : forall m m' A n (bs : list byte),
  rw_cells psegs m A [CB n bs] -> (forall i, 0 <= i < Z.of_nat n -> exists b, m' (wa (A + i)) = Some b) ->
  (forall i, 0 <= i < Z.of_nat n -> wview psegs m' (wa (A + i)) <> None) ->
  exists bs', rw_cells psegs m' A [CB n bs'].
Proof.
  intros m m' A n bs [[Hwf (B0 & B1 & B2)] (W0 & W1 & W2)] SOME WV. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in B1, B2. rewrite app_nil_r in B1, B2. cbn [cells_size csize Nat.add] in W1, W2. rewrite Nat.add_0_r in W1, W2.
  assert (G : forall k, (k <= n)%nat -> exists bs', length bs' = k /\ forall i, (i < k)%nat -> mrd psegs m' (wa (A + Z.of_nat i)) = nth_error bs' i).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. intros i Hi; lia.
    - destruct (IH ltac:(lia)) as (bs' & Hlen & Hbs).
      destruct (SOME (Z.of_nat k) ltac:(lia)) as [b Hb].
      exists (bs' ++ [b]). split. { rewrite length_app; cbn; lia. }
      intros i Hi. destruct (Nat.eqb_spec i k).
      + subst i. rewrite nth_error_app2 by lia. rewrite Hlen, Nat.sub_diag. cbn. unfold mrd. rewrite Hb. reflexivity.
      + rewrite nth_error_app1 by lia. apply Hbs. lia. }
  destruct (G n ltac:(lia)) as (bs' & Hlen & Hbs). exists bs'.
  split; [split; [cbn; split; [exact Hlen| exact I]|]|].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r. split; [exact B0|]. split; [rewrite Hlen; rewrite L in B1; exact B1|].
    intros i Hi. rewrite Hlen in Hi. apply Hbs. exact Hi.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [exact W0|]. split; [exact W1|]. intros i Hi. apply WV. exact Hi.
Qed.

(** ** Reduction whitelists for the D-state (DState's mkD setters/projections) and the cell record (VmCells) *)
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.

(** [vm_rel] for an updated pair (d', c') from [REL : vm_rel .. d c]: field by field *)
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

(** ** V's shape facts out of [VAT] *)
Lemma VAT_lengths : forall m vA c, VAT psegs m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
Proof.
  intros m vA c [[W _] _]. unfold vcells in W. apply cells_wf_app in W. destruct W as [_ W]. cbn in W. tauto.
Qed.

(** gs 1589b7746: the scratch layer's blocks are arena blocks (heap), its pointer cells statics: both outside a fragment's footprint *)
Lemma in_lib_arena : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

Lemma scratch_ok_frame {rc : runConstT} : forall st L m m' W lo hi (d d' : DS) LA,
  scratch_ok m d LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
  munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> ATOP <= lo -> d_t d' = d_t d ->
  scratch_ok m' d' LA.
Proof.
  intros st L m m' W lo hi d d' LA (O1 & O2 & O3 & O4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & PC & J1 & J2 & J3) HP SUB MU WM WB CE ET.
  pose proof ATOP_lo as AL.
  assert (R : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP).
  { intros p A sz Hin. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ Hin)) as (R1 & _ & _ & R4 & _). cbn in R1, R4. lia. }
  assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  pose proof (R _ _ _ I1) as R1. pose proof (R _ _ _ I2) as R2. pose proof (R _ _ _ I3) as R3.
  unfold scratch_ok. rewrite ET. split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|].
  exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
  unfold PDSL_STATICS in *.
  split; [eapply rw_cells_transport; [exact PC| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32; eapply wbelow_disjoint; [exact WB| lia]]|].
  split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 8192; eapply wbelow_disjoint; [exact WB| lia]]|].
  split; [eapply rw_cells_transport; [exact J2| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 16384; eapply wbelow_disjoint; [exact WB| lia]]|].
  eapply rw_cells_transport; [exact J3| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32768; eapply wbelow_disjoint; [exact WB| lia]].
Qed.


(** the scratch layer only reads [d_t] off the D-state *)
Lemma scratch_ok_dt : forall m (d d' : DS) LA, scratch_ok m d LA -> d_t d' = d_t d -> scratch_ok m d' LA.
Proof. intros m d d' LA SC ET. unfold scratch_ok in *. rewrite ET. exact SC. Qed.

Section FrLib.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation MINV := (MemInvP librep hp).

  (** the arena head is a heap address or NULL *)
  Lemma arena_head_range : forall st L m head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) -> 0 <= head < 2^64.
  Proof.
    intros st L m head [|[b t] ar] [|[[b' A] sz] LA] CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (_ & Esz & -> & A0 & TR & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & _). cbn in R4.
    pose proof ATOP_hi. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** vm_rel + vm_wf give the cell record's well-formedness and the field values *)
  (* ------------------------------------------------------------------ *)
  Lemma hs_rel_wf : forall hs cs, hs_rel hp hs cs -> Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall h_wf cs.
  Proof.
    induction hs as [|e hs IH]; intros [|c cs] R W; cbn in R; try contradiction; [constructor|].
    destruct c as [[k p] n]. destruct R as [(E1 & E2 & E4 & E3) R']. inversion W as [|e' hs' [W1 W2] W3]; subst.
    constructor; [| apply IH; assumption]. unfold h_wf, zi31, zu64. lia.
  Qed.

  Lemma vm_rel_wf : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    0 <= PAY < 2^64 -> 0 <= CFG < 2^64 -> zlength (d_prog d) < 2^64 -> zlength (d_cfg d) < 2^64 ->
    0 <= mv_arena c < 2^64 -> length (mv_scratch c) = 64%nat ->
    vmc_wf c.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_fr_lib ()) [] "#,p+p%1p%2p%3p%4p%5p'2p'3g0000S10Q10g000Ng001ZS11g002cS12g003dS13O3g004gg0061Q12Q13p,2hpf3f2f1f0O7g007:S14!sC%f2!sW$8DS15g008_S16g009;S17f5O2g009YS18f5g00:5S19g00:RS1:g00;0S1;g00;US1<O1O1S1=Q1:Q1;!s%4!sE&>O1S1?O1S1@O1S1AO1S1BO1S1CO2S1DO2O2S1EQ1EQ18g00<:S1F!uh%=BS1GQ1!uJ&f5O4O2Q1DO2Q18Q!sK'>LS1H!sK,6!sK-5Q16Q17g00?US1If6O1!sb&!s2$!sL$!ue$@bS1Jg00A<S1Kg00A[S1Lg00B;g00B^S1MQ1?!uD%Ng00C<S1Of7O1!sc$DKS1PQ!s%~!s%~!s%%g00DjS1Q!uX%RO1S1SO1S1TO1S1UO1!s$7S1V!s?9!s$mS1WO3!x4$J!xY%EIS1Xf8O1f;!s?1FUS1Yf8O1!y+%Q!yL/9O4O2!sU1GeS1Zf8O1g00HoS1[!sT1!sR0J7S1\!sR&KES1]!sR>LQS1^!sR&MbS1_!sR>NjS1`!uB$:!s?1P5S1a!uB/H!uB@QDS1b!tB&RSS1c!tB>S`S1d!sR&TmS1eg00V2S1f!sZ11!s\1W=S1g!s\&XMS1h!t0>Y[S1i!sR&ZiS1j!sR>\5S1k!sR&]BS1l!sR>^MS1m!sR&_YS1n!sR>`cS1o!sR&b3S1p!sR>cAS1q!sR&dOS1r!sR>e[S1s!w_%eg00fmS1t!vW@h=S1u!t'&iLS1v!t'>jYS1w!sR&kfS1x!sR>m1S1y!sR&n?S1z!sR>oKS1{!u'+10YS1|!u'?11eS1}!t'%137S1~!t'=14GS20!sR&5XS21!sR>6gS22!sR&8:S23!sR>9KS24!sR&:YS25!sR>;eS26!sR&=0S27!sR>>9S28!sR&?ES29!sR5g01@OS2:!#<2&g01AXS2;!sP0g01B_S2<f8O1O4!t0/ChS2=!t0&E4S2>!t04!sO&F>S2?!sO&GKS2@!sO2O2!s$Wg01HVS2Af9O1f7!t;%Q1Xf:O1f=!v&-Q1Yf;!#6+7<!#3h1Q1Z!sP%[!sJ1!sH/\!sH%]!sH=^!sH%_!sH=`f;!tr4a!tr/H!tr?b!sP%c!t-=d!sH%eQ!#5C-<!{e2Q1g!sM%h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!#3q-!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!#3D+Q!#3?-<O4Q2<f;!#3:/Q2=!so%>!so4!sE%?!sE%@!sE2!~jE!s$7!w0-Yf<O!~_7=!~_6!sP$[!sJ1!sH/\!sH%]!sH=^!sH%_!sH=`f<O1f>!s:0a!tr/H!tr?b!sP%c!t-=d!sH%!~_1=!~_6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~_/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~_:=!~_%<!~_4<!~_2!so&!sE%?!sE%@!sE2!~KE!s$5Q2Af=O1f0!w4'Yf>O!~c7?!~c6?O!~c1@!xO2\!sH%]!sH=^!sH%_!sH=`f?O1fA!s:0a!s\%!~c4@!~c6!sP$c!t-=d!sH%!~c1@!~c6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~c/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~c:@!~c%?!~c4?!~c2!so&!sE%?!sE%@!sE2!~QE!s$5!w--Zf@O!~31A!ww2\!sH%]!sH=^!sH%_!sH=`f@O1fB!s:0a!s\%!~34A!~36!sP$c!t-=d!sH%!~31A!~36!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~3/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~3:A!~3%@!~34@!~32!so&!sE%?!sE%@!sE2!}yE!s$3Q2AfA!#=n-ZfBO!~71C!w{2\fCO!~71D!sH2^!sH%_!sH=`fCO1fE!s:0a!s\%!~74D!~76!sP$c!t-=d!sH%!~71D!~76!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~7/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~7:D!~7%C!~74C!~72!so&!sE%?!sE%@!sE2!~#E!s$3!w+-\fDO!}g1E!wu2^!sH%_!sH=`fDO1fF!s:0a!s\%!}g4E!}g6!sP$c!t-=d!sH%!}g1E!}g6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}g/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}g:E!}g%D!}g4D!}g2!so&!sE%?!sE%@!sE2!}WE!s$1Q2AfE!#<v-\fFO!}k1G!wy2^fGO!}k1H!sH2`fGO1fI!s:0a!s\%!}k4H!}k6!sP$c!t-=d!sH%!}k1H!}k6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}k/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}k:H!}k%G!}k4G!}k2!so&!sE%?!sE%@!sE2!}]E!s$1!w&-^fH!}C2I!ws2`fHO1fJ!s:0a!s\%!}C4I!}C6H!}C2!t-3d!sH%!}C1I!}C6H!}C2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}C/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}C:I!}C%H!}C4H!}C2!so&!sE%?!sE%@!sE2!}5E!s$/Q2AfI!#<--^fJ!}G2K!ww2`fKO1fM!s:0afK!}G8L!}G6K!}G2L!t-2d!sH%!}G1L!}G6K!}G2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}G/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}G:L!}G%K!}G4K!}G2!so&!sE%?!sE%@!sE2!};E!s$/!w$-`fLO1fN!w<0afL!|w8M!|w6L!|w2M!xW2d!sH%!|w1M!|w6L!|w2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|w/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|w:M!|w%L!|w4L!|w2!so&!sE%?!sE%@!sE2!|kE!s$,Q2AfM!#;>-`fNO1fP!w@0afO!|{8P!|{6O!|{2P!x[2d!sH%!|{1P!|{6O!|{2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|{/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|{:P!|{%O!|{4O!|{2!so&!sE%?!sE%@!sE2!|qE!s$,!v~-afP!|a8Q!|a6P!|a2Q!xA2d!sH%!|a1Q!|a6P!|a2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|a/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|a:Q!|a%P!|a4P!|a2!so&!sE%?!sE%@!sE2!|WE!s$'Q2AfQ!#:\-afR!|e8S!|e6S!|e2T!xE2d!sH%!|e1T!|e6S!|e2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|e/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|e:T!|e%S!|e4S!|e2!so&!sE%?!sE%@!sE2!|]E!s$'!v|-bfT!|52U!wm2d!sH%!|51U!|56T!|52!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|5/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|5:U!|5%T!|54T!|52!so&!sE%?!sE%@!sE2!|,E!s$%Q2AfU!#9r-bfV!|92W!wq2dfW!|95X!|96W!|92X!so2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|9/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|9:X!|9%W!|94W!|92!so&!sE%?!sE%@!sE2!|3E!s$%!vz-dfX!{i5Y!{i6X!{i2Y!x:2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{i/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{i:Y!{i%X!{i4X!{i2!so&!sE%?!sE%@!sE2!{cEO!#8z%Y!#8z-dfZ!{m5[!{m6[!{m2\!x>2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{m1\!{m6[!{m2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{m/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{m:\!{m%[!{m4[!{m2!so&!sE%?!sE%@!sE2!{iEO!#8V0gf\!{@2]!wi2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{@1]!{@6\!{@2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{@/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{@:]!{@%\!{@4\!{@2!so&!sE%?!sE%@!sE2O!{>G2Af]!#8,-gf^!{D2_!wm2if_!{D2`!sH2k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{D1`!{D6_!{D2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{D/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{D:`!{D%_!{D4_!{D2!so&!sE%?!sE%@!sE2O!{DG!vv,if`!zt2a!zt4`!zt2!sH3m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!zt1a!zt6`!zt2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zt/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zt:a!zt%`!zt4`!zt2a!zt1`!zt2a!ztIQ2Afa!#78-ifb!zx2c!zx4c!zx2d!zx4c!zx2!sH3o!sH%p!sH=q!sH%r!sH=s!sH%!zx1d!zx6c!zx2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zx/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zx:d!zx%c!zx4c!zx2d!zx1c!zx2d!zxJ!zP/d!zP2e!zP4d!zP2!sH3o!sH%p!sH=q!sH%r!sH=s!sH%!zP1e!zP6d!zP2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zP/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zP:e!zP%d!zP4d!zP2e!zP1d!zP2e!zPGQ2Afe!#6H-kff!zT2g!zT4g!zT2h!zT4g!zT2!sH3q!sH%r!sH=s!sH%!zT1h!zT6g!zT2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zT/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zT:h!zT%g!zT4g!zT2h!zT1g!zT2h!zTH!z+/h!z+2i!z+4h!z+2!sH3q!sH%r!sH=s!sH%!z+1i!z+6h!z+2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!z+/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!z+:i!z+%h!z+4h!z+2i!z+1h!z+2i!z+EQ2Afi!#5X-mfj!z02k!z04k!z02l!z04k!z02!sH3s!sH%!z01l!z06k!z02!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!z0/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!z0:l!z0%k!z04k!z02l!z01k!z02l!z0F!y`/l!y`2m!y`4l!y`2!sH3s!sH%!y`1m!y`6l!y`2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y`/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y`:m!y`%l!y`4l!y`2m!y`1l!y`2m!y`CQ2Afm!#4h-ofn!yd2o!yd4o!yd2p!yd4o!yd5p!yd6o!yd2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!yd/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!yd:p!yd%o!yd4o!yd2p!yd1o!yd2p!ydD!y</p!y<2q!y<4p!y<5q!y<6p!y<2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y</!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y<:q!y<%p!y<4p!y<2q!y<1p!y<2q!y<AQ2Afq!#3x-qfr!y@2s!y@4s!y@5t!y@6s!y@2t!y@4s!y@2!sH3y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y@/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y@:t!y@%s!y@4s!y@2t!y@1s!y@2t!y@B!xp/t!xp5u!xp6t!xp2u!xp4t!xp2!sH3y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!xp/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xp:u!xp%t!xp4t!xp2u!xp1t!xp2u!xp?Q2Afu!#30-sfv!xt5w!xt6w!xt2x!xt4w!xt2!sH3y!sH%z!sH={!sH%!xt1x!xt6w!xt2x!xt4w!xt2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xt:x!xt%w!xt4w!xt2x!xt1w!xt2x!xt@!xG/x!xG2y!xG4x!xG2!sH3y!sH%z!sH={!sH%!xG1y!xG6x!xG2y!xG4x!xG2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xG:y!xG%x!xG4x!xG2y!xG1x!xG2y!xG=Q2Afy!~;/ufz!xK2{!xK4{!xK2|!xK4{!xK2!sH3{!sH%!xK1|!xK6{!xK2|!xK4{!xK2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xK:|!xK%{!xK4{!xK2|!xK1{!xK2|!xK>!w{/|!w{2}!w{4|!w{2!sH3{!sH%!w{1}!w{6|!w{2}!w{4|!w{2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!w{:}!w{%|!w{4|!w{2}!w{1|!w{2}!w{;Q2Af}!}F/wf~!x#1p+01!%zs3!s;%!x,0p+01!%ol3!sN+!x30!sQ'!x62!sS+~!s{?20!sN'!x?-!sN72!sN+3!sN@4!sN+5!sN@6!sN+7!sN@8!sN+9!sN9!xZ9!sI&Q2<!sf&!x`1!s{+>!s{7!xf&!sK+@!sK5O!}gA!xA$A!xA5B!xA7A!xA8B!xA9A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xAEB!xA+A!xA7A!xA5B!xA4A!xA5B!xA9Q2A!sD%!~0-!xH$C!xH5D!xH7D!xH8E!xH9D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xHEE!xH+D!xH7D!xH5E!xH4D!xH5!%e;9!wo3E!wo8F!wo9E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!woEF!wo+E!wo7E!wo5F!wo4E!wo5F!wo7!}7&F!}7/!wv$G!wv8H!wv9H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wvEI!wv+H!wv7H!wv5I!wv4H!wv5!%Yr7!w@3I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@EJ!w@+I!w@7I!w@5J!w@4I!w@5J!w@5!|6&J!|6/!wG$K!wG5L!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wGEM!wG+L!wG7L!wG5M!wG4L!wG5!%N;5!vn3M!vn5N!vn7M!vn5N!vn7M!vn5N!vn7M!vn5N!vn7M!vn5N!vnEN!vn+M!vn7M!vn5N!vn4M!vn5N!vn3!{5&N!{5-!vu%O!vu5P!vu7P!vu5Q!vu7P!vu5Q!vu7P!vu5Q!vu7P!vu5Q!vuEQ!vu+P!vu7P!vu5Q!vu4P!vu5!%BB3!vD3Q!vD5R!vD7Q!vD5R!vD7Q!vD5R!vD7Q!vD5R!vDER!vD+Q!vD7Q!vD5R!vD4Q!vD5R!vD1!z9&R!z9/!vK$S!vK5T!vK7T!vK5U!vK7T!vK5U!vK7T!vK5U!vKEU!vK+T!vK7T!vK5U!vK4T!vK5!%671!ur3U!ur5V!ur7U!ur5V!ur7U!ur5V!urEV!ur+U!ur7U!ur5V!ur4U!ur5V!ur/!y=&V!y=/!uy$W!uy5X!uy7X!uy5Y!uy7X!uy5Y!uyEY!uy+X!uy7X!uy5Y!uy4X!uy5!%&$/!uH3Y!uH5Z!uH7Y!uH5Z!uHEZ!uH+Y!uH7Y!uH5Z!uH4Y!uH5Z!uH,!xA&Z!xA/!uO$[!uO5\!uO7\!uO5]!uOE]!uO+\!uO7\!uO5]!uO4\!uO5!$uj,!tv3]!tv5^!tvE^!tv+]!tv7]!tv5^!tv4]!tv5^!tv'!wE&^!wE/!t}$_!t}5`!t}Ea!t}+`!t}7`!t}5a!t}4`!t}5!$iM'!tLAb!tL+a!tL7a!tL5b!tL4a!tL5!sK$!vI+b!vI$!tS=d!tS+c!tS7d!tS5e!tS4d!tS5!$\|%!su3e!su5f!su4e!su5!sK%!uH%f!xk/!s|$g!s|5h!s|4h!s|5!$P\%4!s8,j!t2&jO1!t#$g01IcS2BQ10!s%$!'B#%f0O2S2CQ18f0!'Cz,BO1O1S2DO1S2EO2O2S2Fi201bpB0120S2G!&n[-p+02!#]4$!t-%2G!%];-p+02!#Xa%8!&o?4p+02GO4O2Q19Q1=Q1:g01JDS2HQ2HQ1;!s+$<!'>~'2IO1S2JO2S2KO!'Dc+!t>3H!sx$!sI%5!uc+!&C}-p+02IO4S2LO2Q16Q2L!&Z;-!sD+M!#3X'6Q2M!&/^-!sI+N!sg&N!uS9IO4!#99/6!w,$<O!%Mi/p+02JO4S2O!ss&O!sL$>O1S2PO!'2e$JiS2Q!xw&!%'I,p+02KO4S2R!x-,2D!vK%SO1S2TO3Q!s_+!sL0S!sL%UO1S2V!sL<U!sL%WO1S2X!zI,!sI/W!sI%YO1S2Z!#7-/!w=%j!t|0LO4S2[!u_&[!uB3L!vN%!sd-l!sF0MO4S2\!sd&\!t&3M!sd4n!sF0NO4S2]!sd&]!sd3N!sd4p!sF0OO4S2^!sd&^!sd3O!sd4r!sF0PO4S2_!sd&_!sd3P!sd4v!sF0QO4S2`!sd&`Q1:!|$,S2a!sa2!#w#/2RO4S2bO!|=$2b!|w+Q!|r%!s%+!|u/cO1S2dO1S2eO2S2f!t-2!#lz/2SO4S2g!t-&gQ!sT4!#Z//2TO4S2h!sT&h!t\,1AO1S2iO2S2j!sg1!#Ra02UO4S2k!sg&k!t=4!#K|02VO4S2l!vV&l!zs-Y!u`%mO1S2n!si2!#FP/2WO4S2o!t?&o!'Pr%!sT-!#Ac/2XO4S2p!sT&p!sT5!#=r/2YO4S2q!tm&q!'S}22mO!'MR+2r!sp%JQ1KQ1Lg01KCS2sQ13O1!#;S12Z!#6Q$!~4$BQ!sK+!s-&1!#5j+g01LTQ13!#8W$t!tW&tQ1C!u,0g01Mc!sM+u!uT&u!uT&O2i211epB012!tY4[!#@L&!uv&!#:}/2\O4S2v!sv&vQ!#9d$!sT-!#;-/2]O4S2w!ts&w!vL$?O1S2x!t{3No!s^0^O4S2y!t4&yQ!yw2g01P<!sV0_O4S2z!sV&z!|@-!{~${O2S2|O!#7=$QIQ!#?w82`O4S2}!#?z$2_O1fkO5!x++!wZ,}O2!x<%RYS2~Q2~!#=9$O2!s'$S30!sh,O2O3g01S9!t,$g01TFS31Q10p+02c!#=n%!#=d'!wa$i221z!w_$2S32!vb$Q1X!tm%1p!|\$6g01TdS33!s?,O1eQ!t#$g01UmS34Q1L!#:z5aO4O2O1Q32g01VMS3!uV7;!sY3S36O2S37Q1LQ!uT+`O1O2S38!#9W'34Q37O1S39!s1$8O1S3:O3S3;g01W4S3<!t7$!#Av$KO1Q34!s`%O1!s?$Kg01WY!ss+f1!sI$f0!#p@$JQ1Kf1f0!vn$X6!s1$2O3i231y!vL$3i241x!s1$4S3=Q37Q39g01XYS3>!sy$9O2Q38Q3:Q!s7&:O2O<f0O4S3?Q3;Q!v+/1NQ1O!uv%!u^$@Q!'XX$!ua+@O1S3AQ1CO3S3BQ!uT?3=Q3@Q3A!tF'AO2Q1WQ1C!s7&1CO2S3CO!vv$YO4S3DQ3BQ!wcFcO4O2S3E!#3?$!tk,EO1S3F!|}$!tv$GO3S3H!tsDEQ3F!ts'FO2Q1VQ3G!s7'GO2S3IO<f8O4S3JQ3Hg01Y3S3K!z&'!#CY0d!tj%LO1S3M!~|&34Q3L!vo%NQ3!w/1d!s>%OO1S3P!sV-O!s>%QQ!t7,!{;1f!t7%RO1S3S!s_-R!s_%T!s_&!va:g!sd%UO1S3V!sd-U!sd%W!sd&!{^+g!s>%XO1S3Y!sV-X!s>%Z!}:%YXS3[g01Z8S3\O1g01ZdS3]Q!s3&[DS3^Q10f!sZ$_g01[bS3`!wP$g01\@S3ag01\dS3b!s;']OS3cg01]nS3dQ3dg01^NS3eg01^nS3fQ!sQ&Q3cQ!sG$Q!sB$_RS3g!tc%`=S3h!v_$7O2S3ig01``S3jg01aGS3k!sA$<O2S3lO4g01ajS3mO7S3ng01bJS3oQ3dO1Q3a!t:7Q!tQ9Q!tL$Q3lg01blS3pg01cSS3q!s<$!t]%=O2S3rQ1MQ2IO1O3S3sO4Q3mO7Q!tB&g01d6S3t!t09n!tJCQ3pQ!t@&!t5$1BO1O3!t2&O7S3uO8O8g01dZ!sn,eO2S3vg01e<f0f2Q3>g01enS3wg01fNS3x!#=s$!s6%nf0f2O2Q3xO!wb$gZ!w0%f!t7$S3yi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128S3zQ10!#8y%1!#M?+6Q17f2O2S3{Q18f!'k<$O2S3|pB1000!s++!sj$}f!~}$!|T8j!#8i$S3~f3fRO3i297__arith!t_$9i2:5cstr3!s5$:i2;!s5$2!s5$;i2<!s5$1!s5$<i2=!s5$0!s5$=i2>4cstr!s4$>i2?9vw_h_len!sG%?i2@3SL!s3%@i2A3H!s3&AQ1Y!#;C,QO6Q33!s:,!#;>'!#Os2aO4Q32Q!#8#%!#6N$JQ3HQ3MQ3NQ3PQ3QQ3SQ3TQ3VQ3WQ3YQ!}s$!s%+g01h9S40Q3\g01hYS41g01iES42!sD%inS43!sR$UO2S44Q!s?$Q!s:&TO2S45!s4'QO2S46O3O3g01jWS47O2Q!t&$Q41!s_1SO2S48!s:1RO2!s71PQ1QO1O2S49Q!s~%S4:O3S4;Q47O2S4<Q3[Q3\!|\$4=O3Q!#4'+kCS4>!sr$!#8#$^Q10f3O2S4?f2g01kaS4@!{j$O4f1!sL04O2f4Q!sD+O4S4AQ!#4f%!~u<t!s=P!~#@iQ3jQ!#4W%>O2S4B!}z&S4C!saA4B!sa$l!~R+!tOYl!tO,!#X<$!#NB%2S4D!#4a'!tV@D!u9-!se&2S4E!u>+F!tk%!#6i]4EQ3pQ!#6A3Q3uO8S4GO8Q3vQ3y!#46$!#4&$!#3y$!#3q$i2B4__x2!s4$Bi2C4__x3!s4$Ci2D4__x4!s4$DQ!|<-!#Ki%3{Q16f2f0!#H~+f!ys$Q16f3f!ub$H!sB%8f!#[7%!#4Z&S4I!#4]-!s+$B!s+$C!s+$Df0!#Zn2jO4S4J!#[m2!s<$KQ3~!~s3!s?$LfPfRO!ui%9!#4z$!#4q$!#4h$!#4_$!#4W$!#4J$!#4C$!#4<&Z!#4<,M!#4<%Z!#4<4]!#4<q!#3335Q4;O3!~L$!~I,!~D'Q!}Mt!#<QEjQ!}E+!|mZ!}[%!|X+S4MQ!{v2!z}E!zu%!zm%!ze<2C!zW%2O2O2S4N!zh&2!#5]$OQ!zb&!zOF4JQ4LQ3~Q4K!yna\!yn-I!yn&\!yn5_!yn~!yn$4!yw-!s/%8!#9X%!z+'!sX,:!#9c%P!#9c-Q!zE~4CQ4M!ys[D!#8P/!{6H!#7=&!zBw3{Q4O!#5{'3f0!#5{$!#J2$4R!z?LLQ!#5B$4J!z?a^!z?-E!z?&^!z?3p+02bQ!#W>$\Q1`!sZ-A!sZ&`!zs4!#EI+H!#W49!{$T3zQ!#FL1H!#FL6f5fQO3!v0[a!uT-=!uT&a!}I5c!}I41!#Zv/!#]S$!#Zq%4S!}dW!|m&!|f+3_!|f[!{[@!#NL$:!#?|'T!|@T!si%2PO2!#8X,!#?f&!#N|kA!#N|04U!}GC!}+'!#r&'!||+!tz%!#Mc,!uo$V!#M}%!x$$S4W!}</f!xa4jO4fOO2!y}[b!y}-9O6g01l?S4X!s?,!z&-!&0w/!z,&S4YO1!z23|!z2/ZQ4YQ3wQ3w!u^+Q1ef0!+<:'!s2$!s[&f0!#\hFbO4O2S4[!#Xj/!#^j$4\!#\z-4[O1S4]!s1$\O1S4^O3S4_!#\zB4[Q4]!#\i%4]O2Q4\Q4^!s7'^O2O<f1O4S4`Q4_!#`H8b!t\%a!#`H14aO1S4b!#`H$4c!tWDaQ4b!tF'b!#`H+!#`=%ZO4S4dQ4c!vSG!#^Q$4e!#`=14eO1S4fQ3GO3S4g!t`DeQ4f!t`'f!#`5+IO<f9O4S4hQ4gQ!#_}:e!tR%iO1S4j!#]V+4i!vL%k!#_}2e!s>%lO1S4m!sV-l!s>%n!#_};!#_?$4oO1S4p!s_-o!s_%q!#_}@h!sd%rO1S4s!sd-r!sd%t!#_}2h!s>%uO1S4v!sV-u!s>%w!#6A3!#Q{%!#6F+!#QF[4T!#O`HT!#4v22c!#Ah$x!#6&,!#4t8!}m-!#7D&!}n$!$$#%!}o'!#40Z!~r,Q3x!~s,!s3$!t'&eQ!|x%!{R%!yy%4jQ4kQ4mQ4nQ4pQ4qQ4sQ4tQ4vQ!w7~jQ3i!#:0HiQ3pQ!v|Q7!ur&7!um$S4y!vuig01mHS4z!vz-4z!vz,n0112000020101S4{!sh$0Q1d!#8i,5O6g01mhS4|!s?,!#8i,h!#J8eg01o1S4}Q1=Q2eO2S4~!v,&1=O2S50!uH&2e!vF,fO2!#Tn%51!s/'2!up'!s\$3g01oYS54g0205S55!t,%f1O3pB0000i2E2HapB012ES56Q53Q54!t9'!t-+pB1!sF$7Q!to&iO2S58Q!td,i!td,j!td,9!s/':!t#&!tO&i!tO,!tI';!tI1j!tI3<!tI&1CO2S5=!tI,1C!tI+1D!tI,>!s/'?!tI01C!tI5@!tI0!sk,!tI'A!ul'{O2S5B!ul-{O2Q4y!t8'C!s/'D!ud1{!tA5E!ud1|!tA3F!tA'JO2S5G!tA-J!w/,K!ud,H!s/'I!tI1J!tI5J!tI1K!tI3Kf1Q3>g020Yg021?!yc'O2Q50eS5LO1S5MQ5Hf4Q!s3%NQ5Cf7!s3&OQ5>f:!s3&PQ59f=!s3&QQ5!|=$!#RU0g021`!s-%2I!s-&j!#6g&49O3Q46!#R]%S5R!sc&!s/8!#Rg'!#S8%!#I$Kg023HS5S!#5kUlg023lS5T!#HM&TO2S5U!#5{&!szYQ!su,VO2S5V!sulXO2S5W!#JsJ!s^,ZO2S5X!#T@,!#cb1!#IyD!$;6&f!vB$3!s60V!s62!$;@'f!tI$!$;&,!#J<&!#py%5Y!#J<2!#70/39O4S5Zf]!#J?&i2F7__sat4!s7%Fi2G!s7&!#9`$Gi2H!s7%38!s7$Hi2I!s7&!uI%Ii2J!s7&4!s7$Ji2K!s7&!#RL$K!s='L!s=&!v0%L!se'M!s=&7!s7$M!t5'N!s=&!#;3$N!t]'O!tn&!#r;$O!u,%!s+$!#;VOg!#:l,1!#SV%g!#:g4j!#]yf4~Q52Q56Q57Q58Q5:Q5;Q5<Q5=Q5?Q5@Q5AQ5BQ5DQ5EQ5FQ5GQ5IQ5JQ5KQ5MQ5HQ5NQ5CQ5OQ5>Q5PQ59Q!#3C'!#3F+P!s/7Q!~Z2!#p|-!#p\-!yT$[f2!#p_+!s20!#Ai'O4!#UDZ!#f4G!#nK%?O2S5\!#Te5!tA9!~eW5\Q5TQ!#4H`!sj&V!sjf!#42H!sS&!#4#=S5]!#aHH!yR&!#TV$4RO2!#3x+2!#4@12!#4@12!#4@-2!#4@-!#~%6!#a`$f0Q5Z!|^2!#4=$^f\f]O!#3B$9!~,-G!s+$H!s+$I!s+$J!s+$K!s2-L!sD-M!sV-N!sh-!#3%[i!#3%+1m!#3%%i!#3%4l!#3%~!#3%cp-!#j~4<!s/7=!#3/C5[f3!~q-3Q!#}04!s+&?!sO;!#3D~!#3D'2HQ1>O1O2S5_!#3IK!tF9g024!~28f5O6!}aB_Q3jQ!#4s65]O8!#k|Ni2P4__p!$0L$PS5`!xB1NQ15f4!#k~$!$e3%!}_'3!~#23!~#23!~#/3Q!$SE5!#{u$8f3!#?H%!~=2!#l}<PS5af!#Hr&5^O2S5bQ5^!~c$l!~c3f[!~b$!#>?$!~b~!~bUk!~b-i!~b&k!~b5n!#>e~!#>ed5`Q!wT$!wI,n!wI4Z!wI~!wI`m!wI-e!wI&m!wI5p!wI~!wIxp!wI4Y!wI~!wI`o!wI-a!wI&o!wI5r!wI~!wIxr!wI4X!wI~!wI`q!wI-]!wI&qp!#qJ6t!wL3S5cO1Q4ZQ5cQ3wQ!#``+s!sz-YO6Q4|!s:,!sz-v!xE44Z!#y/~!#y/D!#>KH!#TX$a!#xMs!#fD,!#x:I!$1Y%Q!$dY+!#w|'|!#<D/!#Tc%!w81jO4fH!#wy\u!xT-U!xT&u!xT5x!}sg!xT~!xT8!#o&1d!#|z/!#Z/MS5d!wq-8f0!$fW&!#YG0S5ef!vI4jO4fG!we]w!we-!$J0&w!we5z!weg5dQ!u8%z!u84F!u8]y!u8-!$?+&y!#4I7|!#4I4f!#4I%f!#4I0{!sz-I!zs&{!sz5~!#4I4Sf<!%Gv$!se'EO6Q4X!s:,!se,!$lI1!vsb!st2jO4fD!vs\20!u8-!$4<%!s:+!u8-3!}l~!}l|!#7B'n!#7B7u!#6TRn!}a6f!v;4jO4fC!wW]2!wC&f|!wT&2!wT55!wT6f9!%9d$!sb$x!sb&4!sb57!sb78!%5,$!sb$t!sb&6!sb,p+02Y!|~$I!sw59!y1~!y1~!y1&r!y1ir!y1:9!y14@!y1]8!wi'p!wi&8!wT,g0257Q1KQ3!s+$1JQ1Kf0Q1VO3i2Q1n!u,$Qf6Q38f0O6!sG%Q38g025SO3S5geQ5geg026`Q36!$no+flf5O4Q2BQ30g028<!$o2,3!xs+>!#5w5!#=l~!#=lj!xs%E!xs7!$;hH2FQ!$;13!v+2jO4f=!xd]=!wO'h!#9W$!s7+!}:-@!wE~!wE|!}:+x!wE]!}:/!${f$!wT5@!wT4<!wT]?!wT'g!wT&?!#5}0X!|h&!$8]-`!$/%$WO3eOQ!%9i$2`O1ei2R2H!#O4$Ri2S:vw_alloc_!}d%Si2T:vw_sched3!$@#$Ti2U8vw_nbits!s8$Ui2V7vw_!s7+Vi2W4vw_h!s4$Wi2X8!$g_&!s8$Xi2Y7vw_liv!%$[$Yi2Z6vw_rng!s6$Zi2[9vw_digest!s9$[i2\>vw_out_writt!sr&\i2]<!s>&byte!tP%]i2^=!uC+bas!t6%^i2_9vw_n_fail!s9$_i2`!uE$_chk!s8$`i2a:vw_last_rc!s:$ai2b!s_%skip!s9$bi2c;!s9$liberr!s;$ci2d7!s;$o!ss%di2e8vw_step!ti%ei2f9vw_budge!uR%fi2g;!sK&_ma!${U$gi2h:vw_repea!vw&hi2i6vw_cu!t=%ii2j:vw_cfg!v{+ji2k;vw_pro!s;,ki2l!s_$f!w#%li2m7!sK&!s7$mfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!,]w'Kn300010!s#$1K112m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T!z@$n3E29!ts$ni2o3E!#gY%o!%#3$n2!tM,2!s/&i2p1H!sK$pi2q3E!}e&q!sX=!sS'r3E26!s3$r!sSEs3E25!s3$s!sSEt3E2!$eW$t!sS+1!sS;u3E2!$f:$u!sSEv3E2!}Q%v!sSEw3E2!#j}$w!sSEx3E2!s3%x!sSEy3E1!wm%y!sSEz3E1!x5%z!sSE{3E1!x0%{!sSE|3E1!x0%|!sSE}3E1!x0%}!sSE~3E1!x0%~!sSD303E1!x0$30!sSE13E1!x0$31!sSE23E1!x0$32!sSE33E1!s3$33!sSE42E!x/$34!sRE52E!x-$35!sRE62E!x,$36!sRE72E!x+$37!sRE82E!x'$38!sRE92E!x&$39!sRE:2E!x%%:!sRE;2E!x$%;!sRE<2E!x#%<!sR=i3=2SL!sL$=i3>2AR!s2$>i3?2C!s>%?i3@2P!s2%@i3A2C!sJ%Ai3B2P!s2%Bi3C1W!s1$Ci3D1!s<%Di3E1c!s1$Ei3F1d!s1$Fi3G3CFG!s3$Gi3H3PAY!s3$Ho").
Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the payload in the two vocabularies: [to_bytes prog] read by [zbyte_at] is [znth prog] *)
  (* ------------------------------------------------------------------ *)
  Lemma zbyte_at_to_bytes : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
  Proof.
    intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
    destruct (Z.ltb_spec i 0); [lia|].
    destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
    - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
      apply unsigned_lit8. exact R.
    - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
  Qed.

  Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
  Proof. intros. unfold to_bytes. apply length_map. Qed.

  (* ------------------------------------------------------------------ *)
  (** ** transports of the invariant's conjuncts across a footprint above the heap / the image data *)
  (* ------------------------------------------------------------------ *)
  Lemma arena_chain_frame : forall st L m m' W lo hi head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> ATOP <= lo ->
    arena_chain psegs m' head ar LA.
  Proof.
    intros st L m m' W lo hi head ar LA CH HP SUB MU WM WB CE. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & _). cbn in R4.
      eapply wbelow_disjoint; [exact WB|]. cbn. lia.
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
  Qed.

  Lemma allocinj_cells_frame : forall m m' W lo hi (d : DS),
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrU.img_hi <= lo ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    intros m m' W lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM WB GT. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM| eapply wbelow_disjoint; [exact WB|]].
      (*     size gate: the plain text's [cbn; lia] here computes Z.of_nat 4096 in unary (2 s); name the size instead *)
      change (Z.of_nat (cells_size _)) with 4096. lia.
  Qed.

  Lemma stdout_file_frame : forall m m' W lo hi so,
    stdout_file m so -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrU.img_hi <= lo -> stdout_file m' so.
  Proof.
    intros m m' W lo hi so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM WB GT.
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
    - eapply rw_cells_transport; [exact F1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact F3| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
  Qed.

  Lemma stdout_ptr_cells_frame : forall m m' W lo hi,
    stdout_ptr_cells m -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrU.img_hi <= lo -> stdout_ptr_cells m'.
  Proof.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
  Qed.

  Lemma prelro_cells0_frame : forall m m' W lo hi,
    prelro_cells0 m -> munch W m m' -> wbelow W lo hi -> AddrU.img_hi <= lo -> prelro_cells0 m'.
  Proof.
    intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. eapply wbelow_outside; [exact WB| lia].
  Qed.

  Lemma bytes_at_block_frame : forall st L m m' W lo hi b A bs,
    bytes_at psegs m A bs -> RHEAP st L m -> blk_addr b <= A -> In b L -> A + zlength bs <= blk_addr b + blk_size b ->
    munch W m m' -> wbelow W lo hi -> ATOP <= lo ->
    bytes_at psegs m' A bs.
  Proof.
    intros st L m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (_ & _ & _ & R4 & _).
    eapply bytes_at_transport; [exact BA| exact MU|]. eapply wbelow_disjoint; [exact WB|]. unfold zlength in END. lia.
  Qed.

  (** [presP] for the spine's window from a footprint inside [lo, SPF + P_TR_FRAME) *)
  Lemma presP_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegs m m' ->
    wbelow W (ac_lo F) (ac_sp F + P_TR_FRAME) ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winF, P_TR_FRAME, PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

  (** the same with intervals either in [lo, SPF + P_TR_FRAME) or inside                  's statics (library-writable image data) *)
  Lemma presP_of_munch2 : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_TR_FRAME) \/ (PLIB_W_LO <= fst iv /\ snd iv <= PLIB_W_HI)) W ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE LS MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. unfold P_TR_FRAME in FW.
    assert (OUT : forall x, (x < ac_lo F \/ ac_sp F + 1312 <= x) -> ~ (PLIB_W_LO <= x < PLIB_W_HI) -> outside W x).
    { intros x Hx Nx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    unfold pclient, PRELRO_LO, winF, P_TR_FRAME, plib_w, PLIB_W_LO, PLIB_W_HI, GLOBALS_TOP in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; clear -H1 H2 AL CE LS; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      apply OUT; clear -Hr R1 R4 R5 AL CE LS; lia.
    - apply OUT; clear -HC NU AL CE LS; lia.
  Qed.

  (** [presP] out of an [rpres] whose exclusion set lies in the frame window or the library-writable statics *)
  Lemma presP_of_rpres : forall F st L (X : Z -> Prop) m m',
    RHEAP st (ac_lb F ++ L) m -> rpres (ac_lb F) (ac_sp F) X m m' -> ATOP <= ac_sp F ->
    (forall a, X a -> winF F a \/ plib_w a) -> presP F (winF F) m m'.
  Proof.
    intros F st L X m m' HP PR CE HX a Ha HC. pose proof ATOP_lo as AL. apply PR; [exact Ha| |].
    - destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right; exact HC| right; left].
      unfold plib_w, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
    - intros Xa. pose proof (HX a Xa) as WU. unfold pclient, PRELRO_LO, winF, P_TR_FRAME, plib_w, ralloc_static, GLOBALS_TOP, PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + clear -H1 H2 WU AL CE. lia.
      + destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        clear -Hr R1 R4 R5 WU AL CE. lia.
      + clear -HC NU WU AL CE. lia.
  Qed.

  Lemma presP_refl : forall F W m, presP F W m m.
  Proof. intros F W m a _ _. split; [reflexivity| intros X; exact X]. Qed.

  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.

  (** the band inside [spriv] is MemInvP's [PCONSTS_any] (UBSan spriv: the bands are its 4th piece) *)
  Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
  Proof. intros F s sv m (_ & _ & _ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

  Lemma presP_mono : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. intros X. apply H2. apply HW. exact X.
  Qed.

  (** the arms' / destructors' narrower windows imply the spine's *)
  Lemma presP_winVP_winF : forall F m m', presP F (winVP F) m m' -> presP F (winF F) m m'.
  Proof.
    intros F m m' H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. unfold winVP, winF, P_TR_FRAME, P_V_OFF in *. lia.
  Qed.
  Lemma presP_none_winF : forall F m m', presP F (fun _ => False) m m' -> presP F (winF F) m m'.
  Proof.
    intros F m m' H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC]. split; [exact H1| intros X; exact X].
  Qed.

  (** the spine-private cells ride across a footprint that avoids them (UBSan r2: scratch [0,48), [64,96), [144,152); bands
      C [48,64), A [96,144), B [152,264); line [264,504) all below V; locals [1152,1208), saves [1208,1312) above it) *)
  Lemma spriv_frame : forall F s sv m m' W,
    spriv F s sv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) P_V_OFF -> disjoint_from W (ac_sp F + P_LOCALS_OFF) (P_TR_FRAME - P_LOCALS_OFF) ->
    spriv F s sv m'.
  Proof.
    intros F s sv m m' W ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3b) & (loc & S4) & S5) MU WM D1 D2.
    unfold PCONSTS in S2. destruct S2 as (S2c & S2a & S2b). unfold P_V_OFF, P_TR_FRAME, P_LOCALS_OFF in D1, D2.
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc2. eapply rw_cells_transport; [exact S1b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc3. eapply rw_cells_transport; [exact S1c| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - unfold PCONSTS. split; [| split].
      + eapply rw_cells_transport; [exact S2c| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_BANDC_OFF; cbn; lia| unfold P_BANDC_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2a| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_BAND_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2b| exact MU| exact WM|]. rewrite const_cellsB_size.
        eapply disjoint_from_sub; [exact D1| unfold P_BANDB_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S3b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_S_OFF; cbn; lia| unfold P_S_OFF; cbn; lia].
    - exists loc. eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_LOCALS_OFF; cbn; lia| unfold P_LOCALS_OFF; cbn; lia].
    - eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_SAVES_OFF; cbn; lia| unfold P_SAVES_OFF; cbn; lia].
  Qed.

  (** hn + line[240] out of one 248-byte junk chunk (kept from the plain text: a pure cell lemma) *)
  Lemma hn_line_recast : forall m A hl, rw_cells psegs m A [CB 248 hl] ->
    exists (hn : Z) (line : list byte), rw_cells psegs m A [C8 (Z_to_bv 64 hn); CB 240 line].
  Proof.
    intros m A hl R.
    assert (L : length hl = 248%nat) by (destruct R as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
    exists (zjunk (firstn 8 hl)), (skipn 8 hl).
    eapply rw_cells_recast; [exact R| cbn; rewrite length_skipn, L; split; [exact I| split; [reflexivity| exact I]]| | reflexivity].
    cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
    pose proof (junk8_C8 (firstn 8 hl) ltac:(rewrite length_firstn, L; reflexivity)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
    rewrite E1. apply firstn_skipn.
  Qed.

  (** ... and across any [presP] with a window inside [winArmP] u below sp (the arms', the destructors', the serializers' + S), given the
      junk bands afterwards ([pscratch], the arm's post) *)
  Lemma spriv_presP : forall F (Wn : Z -> Prop) s sv m m',
    spriv F s sv m -> presP F Wn m m' -> pscratch F m' ->
    (forall a, Wn a -> winArmP F a \/ a < ac_sp F) ->
    0 <= ac_sp F -> ac_sp F + P_TR_FRAME <= 2^64 ->
    spriv F s sv m'.
  Proof.
    intros F Wn s sv m m' ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3b) & (loc & S4) & S5) PR
           ((scr' & P1) & (sc2' & P1b) & (sc3' & P1c) & (hl & P2b) & (loc' & P3)) HW SP0 SPB.
    unfold P_TR_FRAME in SPB.
    assert (T : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1312 ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA NW. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold PCONSTS in S2. destruct S2 as (S2c & S2a & S2b).
    split; [exists scr'; exact P1|]. split; [exists sc2'; exact P1b|]. split; [exists sc3'; exact P1c|].
    split; [| split; [exists hl; exact P2b| split; [exists loc'; exact P3|]]].
    - unfold PCONSTS. split; [| split].
      + apply (T _ _ S2c); [unfold P_BANDC_OFF; lia| unfold P_BANDC_OFF; cbn; lia| unfold P_BANDC_OFF; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
      + apply (T _ _ S2a); [unfold P_BAND_OFF; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BAND_OFF; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
      + apply (T _ _ S2b); [unfold P_BANDB_OFF; lia| rewrite const_cellsB_size; unfold P_BANDB_OFF; cbn; lia|
                            rewrite const_cellsB_size; unfold P_BANDB_OFF; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
    - apply (T _ _ S5); [unfold P_SAVES_OFF; lia| unfold P_SAVES_OFF; cbn; lia| unfold P_SAVES_OFF; cbn; intros a Ha Wa].
      destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
  Qed.

  (** ... and across a [presP] with the EMPTY window (the destructors: everything at/above sp is untouched) *)
  Lemma spriv_presP_none : forall F s sv m m',
    spriv F s sv m -> presP F (fun _ => False) m m' -> 0 <= ac_sp F -> ac_sp F + P_TR_FRAME <= 2^64 -> spriv F s sv m'.
  Proof.
    intros F s sv m m' ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3b) & (loc & S4) & S5) PR SP0 SPB.
    unfold P_TR_FRAME in SPB.
    assert (T : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1312 -> rw_cells psegs m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold PCONSTS in *. destruct S2 as (S2c & S2a & S2b).
    split; [exists scr; apply (T _ _ S1); cbn; lia|].
    split; [exists sc2; apply (T _ _ S1b); cbn; lia|].
    split; [exists sc3; apply (T _ _ S1c); cbn; lia|].
    split; [split; [apply (T _ _ S2c); unfold P_BANDC_OFF; cbn; lia| split; [apply (T _ _ S2a); unfold P_BAND_OFF; cbn; lia|
                                      apply (T _ _ S2b); rewrite ?const_cellsB_size; unfold P_BANDB_OFF; cbn; lia]]|].
    split; [exists line; apply (T _ _ S3b); unfold P_S_OFF; cbn; lia|].
    split; [exists loc; apply (T _ _ S4); unfold P_LOCALS_OFF; cbn; lia| apply (T _ _ S5); unfold P_SAVES_OFF; cbn; lia].
  Qed.

  (** the spine's private cells give the arm its scratch bands (UBSan: the five junk pieces are spriv's own) *)
  Lemma spriv_pscratch : forall F s sv m, spriv F s sv m -> pscratch F m.
  Proof.
    intros F s sv m ((scr & S1) & (sc2 & S1b) & (sc3 & S1c) & S2 & (line & S3b) & (loc & S4) & S5). unfold pscratch.
    split; [exists scr; exact S1|]. split; [exists sc2; exact S1b|]. split; [exists sc3; exact S1c|].
    split; [exists line; exact S3b| exists loc; exact S4].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** closing [MemInvP] after a fragment whose footprint lies in [lo, SPF + P_LOCALS_OFF) and that kept the arena, the library
      and the process globals (the spine's V / scratch / S writes); the const band at [m'] is handed in ([PCONSTS_any]: its flag words may
      have changed) *)
  (* ------------------------------------------------------------------ *)
  Lemma minv_reframe : forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                            (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                            arena_blocks_of d LA -> librep m' d ps LA LBL)
                              (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                            d_arena d' = d_arena d -> librep m d' ps LA LBL)
      F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
    (* the opened invariant at m *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    PCONSTS_any F m' ->
    (* the context *)
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    (* the fragment *)
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F d' st m'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv V REL WF CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
    exists c', LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHC. apply (AMU_vm m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (AMU_frame m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End FrLib.
