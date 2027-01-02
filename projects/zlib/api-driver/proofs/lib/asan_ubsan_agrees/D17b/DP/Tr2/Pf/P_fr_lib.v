(*                        D17b/DP/Tr2/Pf/P_fr_lib.v = the 11-15 D17b/DP/Sp/P_fr_lib.v over the r2 vocabulary (imports only,                         ) *)
(*                       (G2 ORIG_S): Orig/ edition r0b of                 ,                 issued-build text
   (md5                                 ; inlined design, frame 1328; target_run equal to the original up to relocation,           
                                a56b1ab7). Mechanical part by                          imports to the Orig/ twins;
   every address literal by        scan r3 (60c4311b) or by MEANING (       data-object names 2105bf23). NOT COMPILED. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_P_fr_lib () := KReplay.lz_vm "#$LLI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec6DState6dstate00C!sw[6Malloc8ProgDeps4bptrI8!tm^Zlib2zt00!sld4zobj!vKf7VmCells3vmc!vI^!su'5VmRep6vm_relI!sti5vm_wf00!yM,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!z+?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!wY\4!{r$Prelim7zlengthC!|jl_prog!suk5d_cf!ste!{2'8mv_arena!yH82eq!yb49Datatypes3nat00C!sE;6!vf%I45stdpp9bitvector;definitions2bv00!y6>N02!ubl:mv_scratchK!uJ@2!sEA1!t`l7mv!y3i!sw';!sw&_len!s{l5mv_pc!{#k4d!ssg!tj'9mv_op_off!tnk8d!swk!tr'<mv_frame_end!venfe!tql6mv!#3]o:!sv%!zEp:mv_repeats!vck9d!sxl!#6O-ters!wbe!#=h$2zb!udk7d!thj!#3t-step_max!tsk:d!sym!#3'-budget!#3'm!swj!yN/steps!x\n!svi!#:K-n_ok!tok6d!sui!zL/n_liberr!zLn!syl!zL/n_skip!zLn!swj!tr'=mv_saw!vlr<d!s{o!#8f-last_r!#@2k9d!sxl!~>/n_chk!~>n!svi!zV1fail!zVp!swh!tr/failed!trn!swj!|J/alloc_ba!#<[e!|J,!s{n!tz'<mv_out_byte!#9pk;d!szn!tx'>!tx&writt!#E+e!tz&=d!s|p!zf/diges!#?Xn!swj!tr'6mv_rn!#W?n!stg!#?T-liv!|Nl6d!sui!#`D%hs_re!#6#k3d_h!vXl4mv!stn7mv_bi!#N1l6d!sui!#<F/!too7d!sv%!#gUk6vmc!#ek15Lists7ListDef6Forall!#^F>!#ck+1!#`78or00I:!u$Z6Common3Dsl8Dsl!wn%handle00C!s|q_kind!szp3h_!#8]k9d_sched32!sxn!#=N$n!#4%i=!#4%$_!#e4&!#c094prod00K!{+s1C!z>78eq_ind_rC4!#lv%9micromega;ZifyClasses7rew_iff!#mE;6of_nat!smB5mkrel!tX87iff_sym!t034Znat5Nat2Z7inj_iffK!#ii:1!sc>9is_nonneg!#gK;4list01I!u:5:ZM!uE,!t$$!wY$!#k&=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#mq<!v>%!t8J5!t8E7!t8<6option02!x9<8B!v;&C!{&@CZ!sT$Checker_sou!xn?boo!#;&/!sF81!t@A=!t@0C!{^<4fin!#O8l4zu64!~MB2K!u/@!~M02!xSD5Psatz06!sOK!tLO1!#3S?3!sD@1!vro32!x{B!#xIl4zi3!$$N<>pow_po!#8#&!#B@74True!$%t=:pow!sf9!uL,:comparison!sp>7!sL%e!xjK4!~j>3Pol01!$&^?3!#6LE6!#4DH!#7cF3!#=L76!#>~$!#J4lNHANDLESC=!sxZ4D17b2DP3Tr22Pf8P_fr_lib5FrLib9!#Bc%w!#xtl4h_wf!#A-A;!#Au%_revI!#8,B!$3h\3L!u^$ame3ivl!#F6i9aef_cells!#It[!wZ'5DPImg5pseg!ssk:PAEF_BLOCK!sxj8!sx$EXT!wM`4Step8rw!vX%I!x@`!y}%cell!#J6]!sp34C!$1V?7Z_to_bv!$8-<add!t[l2!spl1!#QYjBytes4byte!#RSo9sched_ext!$6w9x!$6X33Nat3sub!vBl5!$7a;3app!sC,!#X<03map!#4He5munch!sogwmonoC<!~Sb!#8v26wbel!$@I-!wd-3and!#B%]!u2,B!~w'_transport!u?t?!u?%_disjointC!yUe:!u&%size!#L6D3!#TU9x01".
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

(** (the MD stepping helpers are in DP/Sp/PSpMD.v) *)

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
    ltac2:(KReplay.run1z (kr_t_P_fr_lib ()) [] "#-6Bp%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000Ng001_S11g002mS12g0043S13O3g005;g006JQ12Q13p,2hpf3f2f1f0O7g007XS14!sC%f2!sW$8gS15g009BS16g009^S17f5O2g00:<S18f5g00:XS19g00;5S1:g00;SS1;g00<8S1<O1O1S1=Q1:Q1;!s%4!sE&>O1S1?O1S1@O1S1AO1S1BO1S1CO2S1DO2O2S1EQ1EQ18g00<]S1F!uh%=jS1GQ11!u,&5O4O2Q1DO2Q18Q!sK'?9S1H!sK,6!sK-5Q16Q17g00@GS1If6O1!sb&!s2$!sL$!ue$AYS1Jg00B3S1Kg00BRS1Lg00C2g00CUS1MQ1?!uD%Ng00D3S1Of7O1!sc$EGS1PQ!s%~!s%~!s%%g00EfS1Q!uX%RO1S1SO1S1TO1S1UO1!s$7S1V!s?9!s$mS1WO3!x4$J!xY%FES1Xf8O1f;!s?1GVS1Yf8O1!y+%Q!yL/9O4O2!sU1HkS1Zf8O1g00J:S1[!sT1!sR0KGS1\!sR&LZS1]!sR>MkS1^!sR&OAS1_!sR>PNS1`!uB$:!s?1Q^S1a!uB/H!uB@S2S1b!tB&TFS1c!tB>UXS1d!sR&VjS1eg00X4S1f!sZ11!s\1YDS1g!s\&ZYS1h!t0>[lS1i!sR&]?S1j!sR>^PS1k!sR&_bS1l!sR>a2S1m!sR&bCS1n!sR>cRS1o!sR&dgS1p!sR>f:S1q!sR&gMS1r!sR>h^S1s!w_%eg00j5S1t!vW@kJS1u!t'&l^S1v!t'>n0S1w!sR&oBS1x!sR=10RS1y!sR%11eS1z!sR>36S1{!u'+14IS1|!u'?15ZS1}!t'&71S1~!t'>8FS20!sR&9\S21!sR>;0S22!sR&<HS23!sR>=^S24!sR&?1S25!sR>@BS26!sR&ARS27!sR>B`S28!sR&D1S29!sR5g01E@S2:!#<2&g01FNS2;!sP0g01GZS2<f8O1O4!t0/HhS2=!t0&J9S2>!t04!sO&KHS2?!sO&LZS2@!sO2O2!s$Wg01MjS2Af9O1f7!t;%Q1Xf:O1f=!v&-Q1Yf;!#6+7<!#3h1Q1Z!sP%[!sJ1!sH/\!sH%]!sH=^!sH%_!sH=`f;!tr4a!tr/H!tr?b!sP%c!t-=d!sH%eQ!#5C-<!{e2Q1g!sM%h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!#3q-!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!#3D+Q!#3?-<O4Q2<f;!#3:/Q2=!so%>!so4!sE%?!sE%@!sE2!~jE!s$7!w0-Yf<O!~_7=!~_6!sP$[!sJ1!sH/\!sH%]!sH=^!sH%_!sH=`f<O1f>!s:0a!tr/H!tr?b!sP%c!t-=d!sH%!~_1=!~_6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~_/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~_:=!~_%<!~_4<!~_2!so&!sE%?!sE%@!sE2!~KE!s$5Q2Af=O1f0!w4'Yf>O!~c7?!~c6?O!~c1@!xO2\!sH%]!sH=^!sH%_!sH=`f?O1fA!s:0a!s\%!~c4@!~c6!sP$c!t-=d!sH%!~c1@!~c6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~c/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~c:@!~c%?!~c4?!~c2!so&!sE%?!sE%@!sE2!~QE!s$5!w--Zf@O!~31A!ww2\!sH%]!sH=^!sH%_!sH=`f@O1fB!s:0a!s\%!~34A!~36!sP$c!t-=d!sH%!~31A!~36!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~3/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~3:A!~3%@!~34@!~32!so&!sE%?!sE%@!sE2!}yE!s$3Q2AfA!#=n-ZfBO!~71C!w{2\fCO!~71D!sH2^!sH%_!sH=`fCO1fE!s:0a!s\%!~74D!~76!sP$c!t-=d!sH%!~71D!~76!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~7/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~7:D!~7%C!~74C!~72!so&!sE%?!sE%@!sE2!~#E!s$3!w+-\fDO!}g1E!wu2^!sH%_!sH=`fDO1fF!s:0a!s\%!}g4E!}g6!sP$c!t-=d!sH%!}g1E!}g6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}g/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}g:E!}g%D!}g4D!}g2!so&!sE%?!sE%@!sE2!}WE!s$1Q2AfE!#<v-\fFO!}k1G!wy2^fGO!}k1H!sH2`fGO1fI!s:0a!s\%!}k4H!}k6!sP$c!t-=d!sH%!}k1H!}k6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}k/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}k:H!}k%G!}k4G!}k2!so&!sE%?!sE%@!sE2!}]E!s$1!w&-^fH!}C2I!ws2`fHO1fJ!s:0a!s\%!}C4I!}C6H!}C2!t-3d!sH%!}C1I!}C6H!}C2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}C/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}C:I!}C%H!}C4H!}C2!so&!sE%?!sE%@!sE2!}5E!s$/Q2AfI!#<--^fJ!}G2K!ww2`fKO1fM!s:0afK!}G8L!}G6K!}G2L!t-2d!sH%!}G1L!}G6K!}G2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}G/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}G:L!}G%K!}G4K!}G2!so&!sE%?!sE%@!sE2!};E!s$/!w$-`fLO1fN!w<0afL!|w8M!|w6L!|w2M!xW2d!sH%!|w1M!|w6L!|w2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|w/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|w:M!|w%L!|w4L!|w2!so&!sE%?!sE%@!sE2!|kE!s$,Q2AfM!#;>-`fNO1fP!w@0afO!|{8P!|{6O!|{2P!x[2d!sH%!|{1P!|{6O!|{2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|{/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|{:P!|{%O!|{4O!|{2!so&!sE%?!sE%@!sE2!|qE!s$,!v~-afP!|a8Q!|a6P!|a2Q!xA2d!sH%!|a1Q!|a6P!|a2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|a/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|a:Q!|a%P!|a4P!|a2!so&!sE%?!sE%@!sE2!|WE!s$'Q2AfQ!#:\-afR!|e8S!|e6S!|e2T!xE2d!sH%!|e1T!|e6S!|e2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|e/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|e:T!|e%S!|e4S!|e2!so&!sE%?!sE%@!sE2!|]E!s$'!v|-bfT!|52U!wm2d!sH%!|51U!|56T!|52!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|5/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|5:U!|5%T!|54T!|52!so&!sE%?!sE%@!sE2!|,E!s$%Q2AfU!#9r-bfV!|92W!wq2dfW!|95X!|96W!|92X!so2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|9/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|9:X!|9%W!|94W!|92!so&!sE%?!sE%@!sE2!|3E!s$%!vz-dfX!{i5Y!{i6X!{i2Y!x:2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{i/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{i:Y!{i%X!{i4X!{i2!so&!sE%?!sE%@!sE2!{cEO!#8z%Y!#8z-dfZ!{m5[!{m6[!{m2\!x>2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{m1\!{m6[!{m2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{m/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{m:\!{m%[!{m4[!{m2!so&!sE%?!sE%@!sE2!{iEO!#8V0gf\!{@2]!wi2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{@1]!{@6\!{@2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{@/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{@:]!{@%\!{@4\!{@2!so&!sE%?!sE%@!sE2O!{>G2Af]!#8,-gf^!{D2_!wm2if_!{D2`!sH2k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{D1`!{D6_!{D2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{D/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{D:`!{D%_!{D4_!{D2!so&!sE%?!sE%@!sE2O!{DG!vv,if`!zt2a!zt4`!zt2!sH3m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!zt1a!zt6`!zt2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zt/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zt:a!zt%`!zt4`!zt2a!zt1`!zt2a!ztIQ2Afa!#78-ifb!zx2c!zx4c!zx2d!zx4c!zx2!sH3o!sH%p!sH=q!sH%r!sH=s!sH%!zx1d!zx6c!zx2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zx/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zx:d!zx%c!zx4c!zx2d!zx1c!zx2d!zxJ!zP/d!zP2e!zP4d!zP2!sH3o!sH%p!sH=q!sH%r!sH=s!sH%!zP1e!zP6d!zP2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zP/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zP:e!zP%d!zP4d!zP2e!zP1d!zP2e!zPGQ2Afe!#6H-kff!zT2g!zT4g!zT2h!zT4g!zT2!sH3q!sH%r!sH=s!sH%!zT1h!zT6g!zT2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zT/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zT:h!zT%g!zT4g!zT2h!zT1g!zT2h!zTH!z+/h!z+2i!z+4h!z+2!sH3q!sH%r!sH=s!sH%!z+1i!z+6h!z+2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!z+/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!z+:i!z+%h!z+4h!z+2i!z+1h!z+2i!z+EQ2Afi!#5X-mfj!z02k!z04k!z02l!z04k!z02!sH3s!sH%!z01l!z06k!z02!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!z0/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!z0:l!z0%k!z04k!z02l!z01k!z02l!z0F!y`/l!y`2m!y`4l!y`2!sH3s!sH%!y`1m!y`6l!y`2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y`/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y`:m!y`%l!y`4l!y`2m!y`1l!y`2m!y`CQ2Afm!#4h-ofn!yd2o!yd4o!yd2p!yd4o!yd5p!yd6o!yd2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!yd/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!yd:p!yd%o!yd4o!yd2p!yd1o!yd2p!ydD!y</p!y<2q!y<4p!y<5q!y<6p!y<2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y</!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y<:q!y<%p!y<4p!y<2q!y<1p!y<2q!y<AQ2Afq!#3x-qfr!y@2s!y@4s!y@5t!y@6s!y@2t!y@4s!y@2!sH3y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y@/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y@:t!y@%s!y@4s!y@2t!y@1s!y@2t!y@B!xp/t!xp5u!xp6t!xp2u!xp4t!xp2!sH3y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!xp/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xp:u!xp%t!xp4t!xp2u!xp1t!xp2u!xp?Q2Afu!#30-sfv!xt5w!xt6w!xt2x!xt4w!xt2!sH3y!sH%z!sH={!sH%!xt1x!xt6w!xt2x!xt4w!xt2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xt:x!xt%w!xt4w!xt2x!xt1w!xt2x!xt@!xG/x!xG2y!xG4x!xG2!sH3y!sH%z!sH={!sH%!xG1y!xG6x!xG2y!xG4x!xG2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xG:y!xG%x!xG4x!xG2y!xG1x!xG2y!xG=Q2Afy!~;/ufz!xK2{!xK4{!xK2|!xK4{!xK2!sH3{!sH%!xK1|!xK6{!xK2|!xK4{!xK2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xK:|!xK%{!xK4{!xK2|!xK1{!xK2|!xK>!w{/|!w{2}!w{4|!w{2!sH3{!sH%!w{1}!w{6|!w{2}!w{4|!w{2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!w{:}!w{%|!w{4|!w{2}!w{1|!w{2}!w{;Q2Af}!}F/wf~!x#1p+01!%zs3!s;%!x,0p+01!%ol3!sN+!x30!sQ'!x62!sS+~!s{?20!sN'!x?-!sN72!sN+3!sN@4!sN+5!sN@6!sN+7!sN@8!sN+9!sN9!xZ9!sI&Q2<!sf&!x`1!s{+>!s{7!xf&!sK+@!sK5O!}gA!xA$A!xA5B!xA7A!xA8B!xA9A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xAEB!xA+A!xA7A!xA5B!xA4A!xA5B!xA9Q2A!sD%!~0-!xH$C!xH5D!xH7D!xH8E!xH9D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xHEE!xH+D!xH7D!xH5E!xH4D!xH5!%e;9!wo3E!wo8F!wo9E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!woEF!wo+E!wo7E!wo5F!wo4E!wo5F!wo7!}7&F!}7/!wv$G!wv8H!wv9H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wvEI!wv+H!wv7H!wv5I!wv4H!wv5!%Yr7!w@3I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@EJ!w@+I!w@7I!w@5J!w@4I!w@5J!w@5!|6&J!|6/!wG$K!wG5L!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wGEM!wG+L!wG7L!wG5M!wG4L!wG5!%N;5!vn3M!vn5N!vn7M!vn5N!vn7M!vn5N!vn7M!vn5N!vn7M!vn5N!vnEN!vn+M!vn7M!vn5N!vn4M!vn5N!vn3!{5&N!{5-!vu%O!vu5P!vu7P!vu5Q!vu7P!vu5Q!vu7P!vu5Q!vu7P!vu5Q!vuEQ!vu+P!vu7P!vu5Q!vu4P!vu5!%BB3!vD3Q!vD5R!vD7Q!vD5R!vD7Q!vD5R!vD7Q!vD5R!vDER!vD+Q!vD7Q!vD5R!vD4Q!vD5R!vD1!z9&R!z9/!vK$S!vK5T!vK7T!vK5U!vK7T!vK5U!vK7T!vK5U!vKEU!vK+T!vK7T!vK5U!vK4T!vK5!%671!ur3U!ur5V!ur7U!ur5V!ur7U!ur5V!urEV!ur+U!ur7U!ur5V!ur4U!ur5V!ur/!y=&V!y=/!uy$W!uy5X!uy7X!uy5Y!uy7X!uy5Y!uyEY!uy+X!uy7X!uy5Y!uy4X!uy5!%&$/!uH3Y!uH5Z!uH7Y!uH5Z!uHEZ!uH+Y!uH7Y!uH5Z!uH4Y!uH5Z!uH,!xA&Z!xA/!uO$[!uO5\!uO7\!uO5]!uOE]!uO+\!uO7\!uO5]!uO4\!uO5!$uj,!tv3]!tv5^!tvE^!tv+]!tv7]!tv5^!tv4]!tv5^!tv'!wE&^!wE/!t}$_!t}5`!t}Ea!t}+`!t}7`!t}5a!t}4`!t}5!$iM'!tLAb!tL+a!tL7a!tL5b!tL4a!tL5!sK$!vI+b!vI$!tS=d!tS+c!tS7d!tS5e!tS4d!tS5!$\|%!su3e!su5f!su4e!su5!sK%!uH%f!xk/!s|$g!s|5h!s|4h!s|5!$P\%4!s8,j!t2&jO1!t#$g01O<S2BQ10!s%$!'B#%f0O2S2CQ18f0!'Cz,BO1O1S2DO1S2EO2O2S2Fi201bpB0120S2G!&n[-p+02!#]4$!t-%2G!%];-p+02!#Xa%8!&o?4p+02GO4O2Q19Q1=Q1:g01O]S2HQ2HQ1;!s+$<!'>~'2IO1S2JO2S2KO!'Dc+!t>3H!sx$!sI%5!uc+!&C}-p+02IO4S2LO2Q16Q2L!&Z;-!sD+M!#3X'6Q2M!&/^-!sI+N!sg&N!uS9IO4!#99/6!w,$<O!%Mi/p+02JO4S2O!ss&O!sL$>O1S2PO!'2e$PBS2Q!xw&!%'I,p+02KO4S2R!x-,2D!vK%SO1S2TO3Q!s_+!sL0S!sL%UO1S2V!sL<U!sL%WO1S2X!zI,!sI/W!sI%YO1S2Z!#7-/!w=%j!t|0LO4S2[!u_&[!uB3L!vN%!sd-l!sF0MO4S2\!sd&\!t&3M!sd4n!sF0NO4S2]!sd&]!sd3N!sd4p!sF0OO4S2^!sd&^!sd3O!sd4r!sF0PO4S2_!sd&_!sd3P!sd4v!sF0QO4S2`!sd&`Q1:!|$,S2a!sa2!#w#/2RO4S2bO!|=$2b!|w+Q!|r%!s%+!ss'c!s,%dO1S2eO1S2fO2S2g!t12!#l}/2SO4S2h!t1&hQ!sT4!#Z2/2TO4S2i!sT&i!t_,1AO1S2jO2S2k!sg1!#Rd02UO4S2l!sg&l!t=4!#L#02VO4S2m!vY&m!zv-Y!u`%nO1S2o!si2!#FS/2WO4S2p!t?&p!'Pu%!sT-!#Af/2XO4S2q!sT&q!sT5!#=u/2YO4S2r!tm&r!'T$22n!'MU,2s!sp%JQ1KQ1Lg01P\S2tQ13O1!#;V12Z!#6T$!~7$BQ!sK+!s-&1!#5m+g01R2Q13!#8Z$u!tW&uQ1C!u,0g01SF!sM+v!uT&v!uT&O2i211epB012!tY4[!#@O&!uv&!#;$/2\O4S2w!sv&wQ!#9g$!sT-!#;1/2]O4S2x!ts&x!vL$?O1S2y!t{3TW!s^0^O4S2z!t4&zQ!yw2g01Ui!sV0_O4S2{!sV&{!|C-!{~$|O2S2}O!#7@$W;Q!#?z82`O4S2~!#?}$2_O1fkO5!x++!wZ,~O2!x<%XPS30Q3!#=9$0O2!s'$S31!sh,O2O3g01Y0!t,$g01ZBS32Q1!s6$c!#=q%!#=g'!'Z%$33i221z!wb$2S34g01Z`S3!tX7!u51aO4S36O2S37Q1LQ!tV+`O1O2S38!#8\&g01[GS39Q37O1S3:Q39Q38O1S3;O3S3<g01[gS3=!t<$!#A$$KO1Q39!se%O1!s?$Kg01\L!#9V%39f1!sI$f0!#oJ$JQ1Kf1f0!uu$\i!s1$2O3i231y!uP$3i241x!s1$4S3>Q37Q3:g01]LS3?!sy$:O2Q38Q3;Q!s7&;O2O<f0O4S3@Q3<Q!v1/1NQ1O!u{%!uc$AQ!'Wb$!tl&Q3AO1S3BQ1CO3S3CQ!uT?3>Q3AQ3B!tF'BO2Q1WQ1C!s7&1CO2S3DO<!~m'3EQ3CQ!whFcO4O2S3F!~F%!tk,FO1S3G!|+$@O1S3HO3S3I!tsDFQ3G!ts'GO2S3JQ1VQ3H!s:'HO2S3KO<f8O4S3LQ3Ig01]fS3M!tr>d!tr%NO1S3O!~3&39Q3N!vw%PQ!sd%!yt+d!s>%QO1S3R!sV-Q!s>%S!sV&!wg+e!s>%TO1S3U!sV-T!s>%V!sV'!#DT3g!tg%WO1S3X!s_-W!s_%Y!s_-!#CZ0h!s_%ZO1S3[!s_-Z!s_%\!{y%^KS3]g01^kS3^O1g01_WS3_Q!s3&`7S3`Q10f!sZ$ag01`US3b!wS$g01a3S3cg01aWS3d!s;'bBS3eg01baS3fQ3fg01cAS3gg01caS3hQ!sQ&Q3eQ!sG$Q!sB$dES3i!sB;iS3j!u#%eTS3k!ue$7O2S3lg01f7S3mg01f^S3n!sA$<O2S3oO4g01gAS3pO7S3qQ!t,9Q!t$$Q3og01gaS3rg01hHS3s!s<$!t9%=O2S3tQ1M!#K<$3O4Q3pO7O7S3ug01hkS3vQ3fO1Q3uO8g01iM!t9,gO2S3wg01iof0f2Q3?g01jaS3xg01kAS3y!#;t$!s6%af0f2O2Q3yO3dg01lM!uc%f!tE$S3zi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128S3{!uM$!#;/+!xH%|Q18f!'hh&S3}pB1000pB1!sZ$~f0p+02lp+02fO2i297__arith!t2$9i2:5cstr3!s5$:i2;!s5$2!s5$;i2<!s5$1!s5$<i2=!s5$0!s5$=i2>4cstr!s4$>i2?9vw_h_len!sG%?i2@3SL!s3%@i2A3H!s3&A!u:+!#3k$2Q18!#9W%!u=$eQ1X!#8W%p+02UO6g01llS40!s?,O1eQ32!w$$!#M-6a!|R$41Q34Q!#6|%!#5K$LQ3IQ3OQ3PQ3RQ3SQ3UQ3VQ3XQ3YQ3[Q!|m$Q3]!|V$Q!|^&Q3aQ!|J&Q3c!zJ9qQ!y`+!sH:!{'AQ3rQ!zy&!zn$2IO1O3S42!zq&Q!zg/O8Q3wQ3z!ya%!yU%!yL%!yD&43Q10!#=@%1!#Qa+!yN$2O2S44Q18f2!yN'45!yN+!yT,46f0Q39!#4S8jO4O2O1S47f1fRO!yW%9!y]%!yT%!yK%!yB%!y:%!y,%!x~%!xw2Q4!'px%41!xs,Y!xs-QO6Q40!s:,!xn-[!#?<348!xfZ!s%'g01n:S49Q3^g01nZS4:g01oFS4;!sD%ooS4<!sR$UO2S4=Q!s?$Q!s:&TO2S4>!s4'QO2S4?O3O3g020XS4@O2Q!t&$Q4:!s_1SO2S4A!s:1RO2!s71PQ1!#:K$4BQ!s~%S4CO3S4DQ4@O2S4E!z~'O3S4FO3!{,'g021DS4G!sr$!s+-!#8w$3O2S4Hf4g021bS4I!zi$O4f4!sL0!|e$Jf4Q!sG+S4KO4f1!sL0!yj$L!sL/O4!|PDh!s=P!|\@lQ3mQ!#9I%?O2S4M!|T+!s^?4M!s^$o!#8t'!tLYo!tL-!#\Q$!'z{'4NO1S4OO2S4P!taIP!ss,4NO2S4Q!s^&S4R!tq%!#3}]4QQ3rQ!#3j8S4S!#3mBi2B4__x2!s4$Bi2C4__x3!s4$Ci2D4__x4!s4$DQ!|k-!#P+%44Q16f2f0O2S4T!#4O&f!zG$Q16f3f!{J$U!#M`$8f!#_X%!#4Y&S4V!#4\-!s+$B!s+$C!s+$Df0!#_72jO4S4W!#`62!s<$XQ47!#3P2!s?$YfPfRO6!#55c8!#55%8!#55+Z!#55,M!#55%Z!#554]!#554Z!#55a!#4+3>Q4DO3Q4@O2!#3B+!#;D'!#38/!~/%f4Q!~U0!~K%H!~Fvq!|{M2cO2S4[!}ta4[Q3mQ!}T,!|t2!{{E!{s%!{k%!{c<2C!{R%2!#<m$\!{c&2!{c$!{Z&!{GF4WQ4YQ47Q4X!zfjZ!zf&Z!zf,\!zf-I!zf&\!zf5_!zf5]!zfs=!zo-!s/%A!#;I%!z|'!sX,C!#;T%^!#;T-_!{=5!{7&!{M2Jf2Q!#;J/H!#:b~!#:bA2HQ1>!#>1$`!#9+H`!{'$!{qh!#;U'!}?G!#:<'!|Cw!#F=$3O2S4a!#8p$!|K$b!#92$4T!|a%!vE$c!|PLX!|P'W!|Pj]!|P&]!|P,^!|P-E!|P&^!|P3p+02b!|?W3{Q!#OO&kp+02eO2!u;b!tY$!#NU'b!u?,`!u?-A!u?&`p!#NP9H!#NP6d!uXW43Q!#KS1H!#KS6f2fQ!#KPed!x/&d!un,a!un-=!un&a!un5c!#5Y4e!z}&!#dc&!#g@$S4f!{L$2S4g!#QV~!#QV,!#41V!#Y:$!#yG$O2S4h!~nT!si%2PO2!#49,!#E;&!#>0\!#S101A!#Zy04i!#3uB!#3Z&!#{u'f0!#EK$!tz&2Q15Q!#YR&!wy'j!#3S-f!x]4jO4fO!}1dQ4e!z=&e!tG&eQ1b!z=-9O6g022@S4k!s?,!zB-!&:|/!zE+lO1!zG3}O2O2!zD'mQ4lQ3xQ3x!#fe%1d!~c%1Q1e!#jC&!tq'1ef1!+FX'!s2$!st&S4ni2E2E9!vB$E!$R]+!ss$a!$[m$3y!#E3$!#hM&3F!#ev/b!z%%o!#h?+GQ39Q4oO1S4pO3S4q!#h7IJQ4oQ4p!#h+%4pO2O<f2O4S4rQ4q!#kU8c!tL%s!#kU14sO1S4t!#kU$4u!tOC4sQ4t!tF'tO!#kU'!#kJ%[O4S4vQ4u!#kJFe!#66$w!#kJ14wO1S4xQ3HO3S4y!t`DwQ4x!t`'xO2!#k?&KO<f:O4S4zQ4yQ!#k/?f!tW%{O1S4|!#he+4{!vQ%}!#k/2f!s>%~O1S50!sV-~!s>$51!#k/2g!s>%2O1S53!sV,52!s>%4!#5K3!#B}%!#5P+!#BD[4h!#B4Hh!#`33dO1O3S55!#54,!#3~8!|L-!#6N&!|M$!$0|%!|N%f0!#3D,!#38K!|b'!}F&!s3$!sw&eS56!~A$E!}@6g023NS57!}E$!{z%!zT%!x{%4|Q4}Q50Q51Q53Q!wG~mQ3l!#9JHlQ3rQ!w4Q7!v6&7!v1$S58!w,^!vJ$!w,'57!w,/9!w,%n0112000020101p+026O!#j]$!wB'!#7m%5O6g023nS5:!s?,!#7m,h!#7j35;!#AqUg025<S5<Q1=Q2fO2S5=!v+&1=O2S5>!uS&2f!vE,gO2!#YY%5?!s/'@!u{'!s\$Ag025dS5Bg026@S5C!t,%f1O3pB0000i2F2Ha!v1$FS5DQ5AQ5B!t9'!t-+pB1!sF$EQ!to&jO2S5FQ!td,j!td,k!td,G!s/'H!t#&!tO&j!tO,!tI'I!tI1k!tI3J!tI&1CO2S5K!tI,1C!tI+1D!tI,L!s/'M!tI01C!tI5N!tI0!sk,!tI'O!ul'|O2S5P!ul-|O2Q58!t8'Q!s/'R!ud1|!tA5S!ud1}!tA3T!tA'JO2S5U!tA-J!w/,K!ud,!#MU%S5W!tI1J!tI5X!tI1K!tI3Yf1Q3?g026dg027J!yc'O2Q5>eS5ZO1S5[Q5Vf4Q!s3%\Q5Qf7!s3&]Q5Lf:!s3&^Q5Gf=!s3&_Q5!#:t$!#V%/g027k!s-%8T!s-%95!#6v&4BO3Q4?!#V1%S5`!sc&!s/8!#V;+5a!#Vg%!#HDKg029SS5b!#5mUog02:7S5c!#Gi&TO2S5d!#5}&!szYQ!su,VO2S5e!sulXO2S5f!#J7J!s^,ZO2S5g!#V2,!#hS1!#I=D!$DE&f!vB$3!s60V!s62!$DO'f!tI$!$D9&!#{|0f!#6|239O4S5hf]!#IS&i2G7__sat4!s7%Gi2H!s7&!#9P$Hi2I!s7%38!s7$Ii2J!s7&!u7%Ji2K!s7&4!s7$Ki2L!s7&!#Qx$L!s='M!s=&!uv%M!se'N!s=&7!s7$N!t5'O!s=&!#:{$O!t]'P!tn&!#:&$P!u,%!s+$!#KkW5;!#36$5;!#S&+g!#:|,1!#S&%g!#:w4j!#:w4i!#UjV5=Q5@Q5DQ5EQ5FQ5HQ5IQ5JQ5KQ5MQ5NQ5OQ5PQ5RQ5SQ5TQ5UQ5WQ5XQ5YQ5[Q5VQ5\Q5QQ5]Q5LQ5^Q5GQ!#3S'!#3V+^!s/7_!~g2!#b$?!s<&2!#jH+!#b8,O4!s41!#TuZ!#jDNHQ4O!#Gz$j!#TC5!tF9!#3#V5jQ5cQ!#4b`!sj&e!sjf!#4LH!sS&!#4A=S5k!#cTH!y_&!#Sz$4cO2!#4:+2!#4Z12!#4Z12!#4Z-2!#4Z-!$'06!#c_$f0Q5h!|n2!#4i$lf\f]O!#3n$9!~Y-H!s+$I!s+$J!s+$K!s+$L!s2-M!sD-N!sV-O!sh-!#3Ud!$N+%5i!#3U+i!#3U+1m!#3U%i!#3U4l!#3U4m!#3U~!#3USp-!#o64E!s/7F!#3[U3!#3[+3!#3[/3!sO;H!sO1!#3z~!#3z02HQ4NO1!#4#$n!#4#K!$>t:2:^!s?7f5O6!~?BnQ3mQ!#5Q65k!$5oD!~8%!s+$Ci2Q4__p!$<O$QS5o!xY1\Q15f4Q4b!~W/3!~W23!~W23!~W/3Q!$]F04aQ18f3!|2&!~f2!#oM<QS5pf!#Yx&5lO2S5qQ5lQ5h!|M239O4f[f\f]O!#?<$!#33~!#33\m!#33%m!#33+k!#33,i!#33%k!#334n!#334r!#?b~!#?bT5oQ!ws$!wh,n!wh4Z!wh~!whir!wh&r!wh,m!wh-e!wh&m!wh5p!wh5s!wh~!whhp!wh4Y!wh~!whis!wh&s!wh,o!wh-a!wh&o!wh5r!wh5t!wh~!whhr!wh4X!wh~!whit!wh&t!wh,q!wh-]!wh&qp!#r`6t!wk5uO1Q4mQ5u!#rE0sp!#rE24ni2R3E16pB112R!#q{+!sQ$!#q{0!#h+%R!sI7!#h#%!#dH%R!#dH31Z!#dH+s!uP-YO6Q5:!s:,!uP-v!uM5vQ4m!#|0~!#|0D!#A=H!#X=$a!#{Ns!#j',!#{;I!$91%Q!$qM+!#{/'}!#?>/!#XZ%!w;1jO4fH!#{+d5!$kh%5v!#ja&Q1u!xs-U!xs&u!xs5x!xs5w!$TU~!$TU0!$$Bj2e!$$B/!#^3MS5x!x8-8f0!$sg&!$Z[15yf!vL4jO4fG!x+f!$ov%5w!#4K+w!x+-!$Ss&w!x+5z!x+5z!#95WxQ!uW%z!uW4F!uWf!$qA%5z!uW,y!uW-!$H=&yp!#6|6|!uZ5{!#6|%{!#6|0{p!#6|6S3E2!x4%Sf!%^h/!#6|8S!sI7!#6|0S!#6|4J!#6|+{!uP-I!}/&{!uP5~!uM5|Q!$4-~!$4--4i!$>L+!$1UG4fQ!$1$4~!yC4E!yCf|!yC&|!$1$+}!vq-EO6Q4k!s:,!vq,!$~v1!vq$}!{t_!sw2jO4fD!uWf}!uW&}!{t+20!uW-!$=`%!s:+!uW-3!uW5~!#7S~!#7Sj!#=H'o!#=H7u!#<ZRoO!#n#7!v>2jO4fC!wvf~!wv&~!wv,2!wb&f|!ws&2!ws55!ws460!$E#]!sw3jO4fB!uTe60!uT%60!uT,4!uT'x!uT&4!uT57!uT51!uT`7!uT4A!uTf!$,7%6!$i>+26!uT't!uT&6!uT/!u5Z1Ip+02i!#qf$b!u/e!sv%`!$/G'!s5'!u=+40!sJ-!w],9!w]52!#3$~!#3$ss!#3$hs!#3$99!y|4@!y|f!$dB$Q62!y|,8!y|'p!y|&8!ws,g02;BQ1KQ37Q1KQ1JQ1Kf0Q1VO3i2T1n!uI$Tf6Q38f0O6!sG%Q38g02;^O3S63eQ63eg02=0Q36!%0w+flf5O4Q2BQ31g02>Q!%1:,3!y:+>!y:54Q!$Lh~!$LhF!#IiH!y:%E!y:7!#@VH2F!#@V4!v/2jO4f=!y'f4!y'&4!#@V'2=!wn'h!#@S$!s7+!}x-@!wd55!wd~!wdl!}x+y!wd]!}x/!%=:$!ws5@!ws4<!wsf5!ws&5!ws,?!ws'g!ws&?!}x0?_!}N&!$G\-`O1O2S66Q1WO3S6!,Yz&39Q66O1S68Q1CO3!$J=B66Q68!$J=%68O!$Kw-!xuW5a!xpO!$33J1C!xV+S69!xW+69!xWHJ!$2U$!v+$!s3%1!s3$!x\2!$\Q%!v}'iO1O2O1f7!x`[O4Q67eQ67eOQi2U2H!#bh$Ui2V:vw_alloc_!#6~$Vi2W:vw_sched3!$TI$Wi2X8vw_nbits!s8$Xi2Y7vw_!s7+Yi2Z4vw_h!s4$Zi2[8!%0W&!s8$[i2\7vw_liv!%G#$\i2]6vw_rng!s6$]i2^9vw_digest!s9$^i2_>vw_out_writt!sr&_i2`<!s>&byte!tP%`i2a=!uC+bas!t6%ai2b9vw_n_fail!s9$bi2c!uE$_chk!s8$ci2d:vw_last_rc!s:$di2e!s_%skip!s9$ei2f;!s9$liberr!s;$fi2g7!s;$o!ss%gi2h8vw_step!ti%hi2i9vw_budge!uR%ii2j;!sK&_ma!%Br$ji2k:vw_repea!vw&ki2l6vw_cu!t=%li2m:vw_cfg!v{+mi2n;vw_pro!s;,ni2o!s_$f!w#%oi2p7!sK&!s7$pfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!,|F'Kn300010!s#$1K112p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W!z@$q3E2!#Vr$qi2r3E!#{y%r!%FP$n2!tM,2!s/&i2s1H!sK$si2t3E!}+&t!sX=!sS'u3E2!#XQ$u!sSEv3E25!s3$v!sSEw3E2!%#`$w!sS+1!sS;x3E2!%$C$x!sSEy3E2!}Q%y!sSEz3E2!$#E$z!sSC!s+$S!syE{3E1!wf%{!sSE|3E1!x-%|!sSE}3E1!x%%}!t{HR!syE~3E1!wz%~!sSD303E1!wz$30!sSE13E1!wz$31!sSE23E1!wz$32!sSE33E1!wz$33!sSE43E1!s3$34!vRHE!syE52E!wy$35!sRE62E!wx$36!sRE72E!|z$37!sRE82E!w}$38!sRE92E!w|%9!sRE:2E!w{%:!sRE;2E!wz%;!sRE<2E!wy%<!sR=i3=2SL!sL$=i3>2AR!s2$>i3?2C!s>%?i3@2P!s2%@i3A2C!sJ%Ai3B2P!s2%Bi3C1W!s1$Ci3D1!s<%Di3E1c!s1$Ei3F1d!s1$Fi3G3CFG!s3$Gi3H3PAY!s3$Ho").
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

  Lemma aef_cells_frame : forall m m' W lo hi (d : DS),
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrP.img_hi <= lo ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_fr_lib ()) [] "#&OIp%1p%2p'2g00C2S10g00CUS11g00;SS12Q!s%1g00<8S13O1O1S14O1S15O1S16!s7%7O1S18O1g02@JQ10Q11Q!sG%9O1S1:O1pB1000S1;Q1;g01_WS1<g02@lO1g0!s@$=Q1=g000Ng001_S1>g002mS1?g0043S1@O3g02B3S1AQ1?Q1@g02CDS1Bg02DQS1Cg02EcS1Df5f0O7g008gS1Eg02G3S1FQ1Bf6Q1Cg01n:S1Gg02H>S1Hg02IHg02JRS1IQ19g00;5S1JQ!uc$2O1g01^KS1KQ1HO1O3S1LO4Q1EQ!sy&g02K8S1MQ1CQ1JQ!v:%NO2S1OQ1GQ!t/$KUS1PQ1IQ18g01TWS1QQ1>!u<%f1O4O2O1!sS%Q!sN-UiS1R!sN6!tX'O3!tW0Q!tR,6O1S1SO2S1T!tR+L_S1U!t&'0<]S1Vg02MiS1Wg02O;S1Xg00?9S1Y!tB11O2!tF24g02PRS1ZQ1<Q1:O1S1[Q1[Q1Eg00AYS1\g00B3S1]g00BRS1^Q1:f0O2S1_g02PlS1`g00EGS1aQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00EfO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1bQ1^Q1WQ1XQ!%a3-2O4O1S1cO2O2O3!%bE%7Q1D!%b2'QCS1dQ1bg02RMS1eQ1:g02RjS1fQ1=Q1:Q1IQ!%g%$gQ1cO4f0O3O2!%b%-O2i204restpB0120!t;$2g02SFS1hf5f7f6O3g02TOS1iQ1Bf8f7!s7$UXS1jf7f6f5O3g009BS1kQ1JQ!%i33!s%5g01O]S1l!s4$lQ!s/,3!vNEO!vR$mf7O2Q!%hY&Q1BQ1CQ1Df:f6O7!%ic$!s+5f0!vd&8!sT$!%go/9Q!%gW&!%g&'Q!%gM-4!%gM7Q!%gH-4!%gH@9Q!%g5&Q!%g0&Q1V!xg64!%ft8Q1ZQ!%fg&Q1\Q1]Q1_Q1`Q!yW;5!yW%n!yW0:!yW+Q!yR$Q!yM$Q!yH,gQ1n!y@9!y8/!uM,:!vWB5!vWE5!vWA:!vW=n!vEf6!vE%o!vE0;!vEFo!vECQ1hf9f;f:O3Q!|K%<f;O3Q1jf;f:f9O3Q1kQ1mf;!{28>f:!{2F<!wFB7!wFE7!wFA=!zwK8!zwj9!wX%p!wX0>!wXFp!wXEE!su,!uK;p!u9f:!u9%q!u90?!u9Fq!u9AQ1hf=f?f>!yi+@f?!yi%?f>f=!yi+?!yi8Bf>!yiF@!x_K;!x_j=!vL%r!vL0B!vLFr!vLC!tWR>!tW%s!tW0C!tWFs!tW?Q1hfAfCfB!w{+DfC!w{%CfBfA!w{+C!w{8FfB!w{A!uUL@!uU%t!uU0E!uUFt!uU9!tF-^Q1:f1O2!tM?A!tM%u!tM0F!tMFuO4f1!tM3Q1hfEfGfF!vt+HfG!vt%GfFfE!vt+G!vt8JfF!vtA!uN-3!uNAC!{m+!uK'I!uKF!sj1D!sj$4f4!u]7HfJfI!u]+KfJ!u]%JfIfH!u]+JO2g02W0S1v!tT&M!#Bm0!#BG'!s2+l!#Bv0!s8%!wj$w!#BaDx!#Ax1MQ1MQ1xQ!&&\$y!#:2>I!#:2DI!#:24S1zO4S1{!tA6SO2S1|!#4bGI!zC%}!#4e2S1~O4S20!#3:SJ!sw$2!xo1N!wAL!s2+!w9E22!yjB21!#45>S23O2S24O2S25!yC%KS26Q1BfLfNf!vh%LfEf3f2g02XaS27fLfKfJQ1xg01[GS28g02ZBS29Q1L!tb%:f1p-0!tR$Kg01^kS2;O1Q1<Q2;O1g01`7Q1=f1O2S2<g01`US2=Q1=!sB$a3S2>g01aWS2?!s;'bBS2@g01baS2AQ2Ag01cAS2Bg01dES2CQ!sQ&Q2@Q!sG$Q!sB%iS2DQ1=g01eTS2E!ta$mO2g01f7S2Fg01f^!s;$!u}$GO4g01gAS2HO7S2Ig01hkS2JQ2AO1g029SS2K!t97Q!tP9Q!tK&2[PS2LQ1=Q!tQ&xO2S2M!s4'!&4G'3Q2FQ2GO4Q2HO7g02:^!s}7f3O6S2NO7O8g01iM!sJ,BO2S2Og01iof0f2g01]Lg01jaS2Pg01kAS2QO2Q1\Q!s6%af0f2O2Q2QO3dg01lM!&7X$9^f!y=$S2Ri214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yu$4i254__p!s4%5!y&'kQ1mf0O2S2Sg01PBS2T!s;$!z+%!v+'f1O2f2O2!#7&'124!s+$5f0Q1kfK!ve$fLf1O3i267__arith!tU$6Q!sy/2:O2fKO2Q1k!zv$O2O2eO7O:Q1vQ1{Q25Q!{Y0yQ1zfAf3f2Q!{T,yQ28Q29Q1z!{J%U!{J-Q!{E/Q2<Q!{4&Q2>!y,9IQ!yk&Q!yfVQ!ya&!s+%!y\+N!yW%!yi+5O1S2VO2S2W!yo2Q!yR%Q2OQ2R!xF%!x:%!x1%!x%%!wy02S!vo-yQ2V!weHy!we'!wZ4yQ2U!wZ0y!wZ020Q24!wZ1|Q1~f=!wZ2|!wZ'~!wZ%X!wZ~!wZXS!wZ%!wGr|!wGK|!wG<|Q2X!wG0|!wG+g02\3Q1[Q23f9!|0$!#A+,9!#A+2}!#;%/MQ!#:-C1}O4f9!#:-0S2YO4f!}<122Q2Yf4!x`122!x`&2Y!x`%Z!x`~!x`I!xW$22O2!}1-!#]u47!#=M2[!#8=3!y'a22Q2[!y'G22!y';22Q2Z!y'/22!y'+O4!s$'!#G]5MfIO7ei272GT!to$7i282WB!s2$8i292WM!s2$9i2:2MU!s2$:i2;2A!uG%;i2<2LR!s2$<f1f0O2n211100001012!s/$00i2=1H!sK$=!#@L$!sQ%i2>1xn20!sV-12>!uu$012=i2?2A!v]%?!t&'0!t&4!sR'@2A!#AQ$@!tV=!sR'A2A!#:x$A!s~EB1d!s1$Bi2C2hi!s2$Ci2D2lo!s2$Di2E1W!s1$Ei2F2m'!s2$Fi2G1m!s1$Go").
Qed.

  Lemma stdout_file_frame : forall m m' W lo hi so,
    stdout_file m so -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrP.img_hi <= lo -> stdout_file m' so.
  Proof.
    intros m m' W lo hi so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM WB GT.
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
    - eapply rw_cells_transport; [exact F1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact F3| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
  Qed.

  Lemma stdout_ptr_cells_frame : forall m m' W lo hi,
    stdout_ptr_cells m -> munch W m m' -> wmono psegs m m' -> wbelow W lo hi -> AddrP.img_hi <= lo -> stdout_ptr_cells m'.
  Proof.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]].
  Qed.

  Lemma prelro_cells0_frame : forall m m' W lo hi,
    prelro_cells0 m -> munch W m m' -> wbelow W lo hi -> AddrP.img_hi <= lo -> prelro_cells0 m'.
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

  (** [presP] for the spine's window from a footprint inside [lo, SPF + 1200) *)
  Lemma presP_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegs m m' ->
    wbelow W (ac_lo F) (ac_sp F + 1328) ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winF, P_TR_FRAME, PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

  (** the same with intervals either in [lo, SPF + 1200) or inside                  's statics (library-writable image data) *)
  Lemma presP_of_munch2 : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F + 1328) \/ (PLIB_W_LO <= fst iv /\ snd iv <= PLIB_W_HI)) W ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE LS MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ ac_sp F + 1328 <= x) -> ~ (PLIB_W_LO <= x < PLIB_W_HI) -> outside W x).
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

  (** the band inside [spriv] is MemInvP's [PCONSTS_any] *)
  Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
  Proof. intros F s sv m (_ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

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

  (** the spine-private cells ride across a footprint that avoids them (P: scratch [0,96), band [96,288), hn+line [288,536),
      locals [1184,1240), saves [1240,1328)) *)
  Lemma spriv_frame : forall F s sv m m' W,
    spriv F s sv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) 520 -> disjoint_from W (ac_sp F + 1168) 160 ->
    spriv F s sv m'.
  Proof.
    intros F s sv m m' W ((scr & S1) & S2 & (hn & S3) & (line & S3b) & (loc & S4) & S5) MU WM D1 D2.
    unfold PCONSTS in S2. destruct S2 as [S2a S2b].
    split; [| split; [| split; [| split; [| split]]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - unfold PCONSTS. split.
      + eapply rw_cells_transport; [exact S2a| exact MU| exact WM|]. rewrite const_cells_size. eapply disjoint_from_sub; [exact D1| unfold P_BAND_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact S2b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_PRIME_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia].
    - exists hn. eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_HN_OFF; cbn; lia| unfold P_HN_OFF; cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S3b| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| unfold P_S_OFF; cbn; lia| unfold P_S_OFF; cbn; lia].
    - exists loc. eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_LOCALS_OFF; cbn; lia| unfold P_LOCALS_OFF; cbn; lia].
    - eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| unfold P_SAVES_OFF; cbn; lia| unfold P_SAVES_OFF; cbn; lia].
  Qed.

  (** hn + line[240] out of one 248-byte junk chunk *)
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
      three junk bands afterwards ([pscratch], the arm's post) *)
  Lemma spriv_presP : forall F (Wn : Z -> Prop) s sv m m',
    spriv F s sv m -> presP F Wn m m' -> pscratch F m' ->
    (forall a, Wn a -> winArmP F a \/ a < ac_sp F) ->
    0 <= ac_sp F -> ac_sp F + 1328 <= 2^64 ->
    spriv F s sv m'.
  Proof.
    intros F Wn s sv m m' ((scr & S1) & S2 & (hn & S3) & (line & S3b) & (loc & S4) & S5) PR ((scr' & P1) & (hb & P2) & (hl & P2b) & (loc' & P3)) HW SP0 SPB.
    assert (T : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1328 ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA NW. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold PCONSTS in S2. destruct S2 as [S2a S2b].
    split; [exists scr'; exact P1|]. split; [| split; [| split; [exists hl; exact P2b| split; [exists loc'; exact P3|]]]].
    - unfold PCONSTS. split.
      + apply (T _ _ S2a); [unfold P_BAND_OFF; lia| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia| rewrite const_cells_size; unfold P_BAND_OFF; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
      + apply (T _ _ S2b); [unfold P_PRIME_OFF; lia| unfold P_PRIME_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; intros a Ha Wa].
        destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
    - assert (L8 : length hb = 8%nat) by (destruct P2 as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
      exists (zjunk hb). eapply rw_cells_recast; [exact P2| cbn; split; exact I| | reflexivity].
      rewrite (junk8_C8 hb L8). cbn [cells_bytes cbytes app]. rewrite app_nil_r. reflexivity.
    - apply (T _ _ S5); [unfold P_SAVES_OFF; lia| unfold P_SAVES_OFF; cbn; lia| unfold P_SAVES_OFF; cbn; intros a Ha Wa].
      destruct (HW a Wa) as [X|X]; [| lia]. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in X. lia.
  Qed.

  (** ... and across a [presP] with the EMPTY window (the destructors: everything at/above sp is untouched) *)
  Lemma spriv_presP_none : forall F s sv m m',
    spriv F s sv m -> presP F (fun _ => False) m m' -> 0 <= ac_sp F -> ac_sp F + 1328 <= 2^64 -> spriv F s sv m'.
  Proof.
    intros F s sv m m' ((scr & S1) & S2 & (hn & S3) & (line & S3b) & (loc & S4) & S5) PR SP0 SPB.
    assert (T : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 1328 -> rw_cells psegs m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold PCONSTS in *. destruct S2 as [S2a S2b].
    split; [exists scr; apply (T _ _ S1); cbn; lia|].
    split; [split; [apply (T _ _ S2a); rewrite ?const_cells_size; unfold P_BAND_OFF; cbn; lia| apply (T _ _ S2b); unfold P_PRIME_OFF; cbn; lia]|].
    split; [exists hn; apply (T _ _ S3); unfold P_HN_OFF; cbn; lia|]. split; [exists line; apply (T _ _ S3b); unfold P_S_OFF; cbn; lia|].
    split; [exists loc; apply (T _ _ S4); unfold P_LOCALS_OFF; cbn; lia| apply (T _ _ S5); unfold P_SAVES_OFF; cbn; lia].
  Qed.

  (** the spine's private cells give the arm its scratch bands *)
  Lemma spriv_pscratch : forall F s sv m, spriv F s sv m -> pscratch F m.
  Proof.
    intros F s sv m ((scr & S1) & S2 & (hn & S3) & (line & S3b) & (loc & S4) & S5). unfold pscratch.
    split; [exists scr; exact S1|]. split; [| split; [exists line; exact S3b| exists loc; exact S4]].
    exists (cells_bytes [C8 (Z_to_bv 64 hn)]).
    eapply rw_cells_recast; [exact S3| cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes app]; rewrite !app_nil_r; reflexivity| reflexivity].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** closing [MemInvP] after a fragment whose footprint lies in [lo, SPF + 1184) and that kept the arena, the library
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
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    PCONSTS_any F m' ->
    (* the context *)
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    (* the fragment *)
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1168) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F d' st m'.
  Proof.
    intros AMU_frame AMU_vm F d d' st m m' W c c' LA LBL errv V REL WF CH SC HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
           AOK PEND CEND ABO MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.   (* PKC: R6,            C1 *) unfold P_TR_FRAME, ARM_STACK_P in *.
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
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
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
