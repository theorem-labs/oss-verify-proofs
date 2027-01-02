(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes Decode Image CTree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import NodesEvs.                   
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP CMonad CLogic STree Malloc Stdio PState HarnessC Adapter AdapterC Driver DriverC Prog ProgC
  KInv KLink KEv KEvP StepB ModelInv FreshIface TargetSafeC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import RSim PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import ExFlushIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import OldShims.                   
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import DecodeR DecodeR2 OpenSafeR.                   
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ModelInvC () := KReplay.lz_vm "##jbI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list!sF/5Lists7ListDef6Forall00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Prelim7zlength!sn\8ModelInv;ARG_MAX_LEN!stW3Lib9OpenSafeR5argokC!v9:3mapI45stdpp9bitvector;definitions2bv00K!w^=N02!sD=8positive!sKI3C!tY@7Z_to_bv!uC<nthK!y:;3nat!tT/!sE71K!yxA1!y;]CLogic:cspecP_seqI!z-]State!s,&!{|?unit!sF>9Empty_set00!uO^Monad5clift!sl\4Prog7startup!tZc6cmbind!sm\7D!sC$C:main_model!srW6Malloc8ProgDeps4bptr!v@a2io!tXg:raw_m!s:$!sug8raw_free!uSa:!s|$_ini!y^]5ProgC4runC!t[a;!t[%count!y_eexit!y_%I4ELinuxProcessSemantics?!s<25!~;$5Model!}y45Logic3and00C:!tkZ9!#9e&C3Kit3own!#3O<prod!#8S?Z01!tr82eq!#4O>bool00C6!v2I3Sys2Fs4File>lowest_fd_noneC!vuQm_fdsK!teA2!uG85False!#6-_!sn$;!#8W%lift!x1j>own_!#6A%_fd!tpkbind!xJ:x!u~^!u2,@!#6e+_specC!v-j:own_m_weak!sxj5own_f!ssj8own_perm!#>G\!#3e$8diag_msg!wT^!#ER'7!ss$ok!u[odiag!{Joinit_!#:\$!s|i9own!#89a!wR&9MAX_INPUT!sp\;TargetSafeC8TR_ENTRY!u_j6runC_P!xKominv!svj7!|m$ds!{+e2GIC!#I_;fst!sC=sndK!#;M@1!#5Ie4fk_F!z&]!#Ip$4ps_!#3C\4KInv4mled00!ska6creach!sm^5KLink2KL!#<F^!#M+%ps_brkC4!#U?%!#P/$4List4incl!t-]!#Fs$4c!#I;_KInv7ld_liveI!tr65NoDup!#7of3Gso!sle5so_ok!w[c5ps_!t\Y!#Wq02MXC!#?p68eq_ind_!w_]:FreshIface4cntr!#Fi?!#WqG1!xM+9micromega:ZM!s1';!#\o$!tr$00K!sR56VarMap1t!sp8!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op2!#Zx>unit01!un<8B!t\&C!x?@CZ!sT$Checker_sou!#9@3!#M%+1!#KBA1!t:A=!t:0C!y5<4f!#XU^!{z-8cntr_nil!#;Be3RDX!wzI3!t<f@!#T%+!#J{o8own_ex!#WQ]!#M}%6!#M}$!sm\!#X@$:prog_withC".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section DriverSpecC.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> Monad.M St (option ptr).
Variable drv_free : ptr -> Monad.M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> Monad.M St unit.
Variable run : Z -> list Z -> MC St Z.
Variable alloc_count : Monad.M St Z.
Variable own : list (ptr * Z) -> Z -> assn St.

Hypothesis Hm : forall X k n s0, 0 <= n <= 2^62 -> FPRE X k n ->
  mspecP (fun s mo => s = s0 /\ own X k s mo) (drv_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) (k + 1) s mo /\ n < 2^63 | None => False end).
Hypothesis Hf : forall X k p n, mspecP (own ((p, n) :: X) k) (drv_free p) (fun _ => own X k).
Hypothesis Hperm : forall X Y k s mo, Permutation X Y -> own X k s mo -> own Y k s mo.
Hypothesis Hkle : forall X k k' s mo, k <= k' -> own X k s mo -> own X k' s mo.
Hypothesis Hdiag : forall X k d, diag_ok d -> mspecP (own X k) (io_diag io d) (fun _ => own X k).
Hypothesis Hexit : forall X k, mspecP (own X k) (io_exit io) (fun _ => own X k).
Hypothesis Hinit : forall X k bm, mspecP (own X k) (alloc_init bm) (fun _ => own X k).
Hypothesis Hcount : forall X k, mspecP (own X k) alloc_count (fun _ => own X k).
(* [comment removed for export] *)
Hypothesis Hrun : forall X k cfg payload, zlength payload <= MAX_INPUT -> TR_ENTRY X k ->
  cspecP (own X k) (run cfg payload) (fun _ s mo => exists LK k', own (LK ++ X) k' s mo /\ 0 <= k').
Hypothesis Hown_minv : forall X k s mo, own X k s mo -> minv mo /\ m_halted mo = None.
(*        or2: the run invariant MX (OpenSafeR) rides in [own]: a model that keeps the memory maps keeps [own]
   when it also keeps MX. *)
Hypothesis Hown_fds : forall X k s mo mo', own X k s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> MX mo' -> own X k s mo'.
Hypothesis Hown_mx : forall X k s mo, own X k s mo -> MX mo.

Local Ltac retP := apply mspecP_ret; intros ? ? HH; exact HH.

Lemma own_after_node : forall X k s mo n rsp mo' evs,
  own X k s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> mx_node n -> own X k s mo'.
Proof.
  (*        sp1: #2049 minv_preserved needs nsafe; the plain io nodes do not.        or2: the mx_node io nodes,
     which also keep MX. *)
  intros X k s mo n rsp mo' evs Ho Hst Hvm Hpl. destruct (Hown_minv _ _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_plain n mo rsp mo' evs (mx_node_plain n Hpl) Hmi Hh Hst) as [Hh' Hmi'].
  eapply Hown_fds; eauto. exact (MX_after_node n mo rsp mo' evs Hpl (Hown_mx _ _ _ _ Ho) Hst).
Qed.

(*        or2: the read-only open of an argv[1] name keeps [own] *)
Lemma own_after_openr : forall X k s mo p rsp mo' evs,
  own X k s mo -> argok p -> nstep (NOpenR p) mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> own X k s mo'.
Proof.
  intros X k s mo p rsp mo' evs Ho Hok Hst Hvm. destruct (Hown_minv _ _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_openr p mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi'].
  eapply Hown_fds; eauto. exact (MX_after_openr p mo rsp mo' evs Hmi (Hown_mx _ _ _ _ Ho) Hok Hst).
Qed.

(* [comment removed for export] *)
Lemma malloc_specP : forall X k n, 0 <= n <= 2^62 -> FPRE X k n ->
  mspecP (own X k) (drv_malloc n) (fun r s mo => match r with Some p => own ((p, n) :: X) (k + 1) s mo /\ n < 2^63 | None => False end).
Proof.
  intros X k n Hn HF. apply mspecP_pointwise. intros s0 mo0 H0.
  eapply mspecP_pre; [apply (Hm X k n s0 Hn HF)|]. intros s mo [-> ->]. auto.
Qed.

(* [comment removed for export] *)
Definition RDX (X : list (ptr * Z)) : Prop := C31 X = 0 /\ C40 X = 0 /\ C44 X = 0.

Lemma buf_counts : forall X (b : ptr) j, (j <= 10)%nat -> RDX X ->
  C31 ((b, 65536 * 2 ^ Z.of_nat j) :: X) = 0 /\ C40 ((b, 65536 * 2 ^ Z.of_nat j) :: X) = 0 /\ C44 ((b, 65536 * 2 ^ Z.of_nat j) :: X) <= 1.
Proof.
  intros X b j Hj (A & B & C). unfold C31, C40, C44 in *.
  assert (65536 <= 65536 * 2 ^ Z.of_nat j) by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j)); nia).
  rewrite !cntr_cons_out by lia. pose proof (cntr_cons_le 65517 74876 b (65536 * 2 ^ Z.of_nat j) X). lia.
Qed.

Definition rd_inv (X : list (ptr * Z)) (k0 : Z) (st : rd_st) : assn St := fun s mo =>
  exists j k, (j <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat j) /\ k0 <= k <= k0 + 1 + Z.of_nat j
    /\ own ((rd_buf st, rd_cap st) :: X) k s mo /\ zlength (rd_content st) <= rd_cap st.

Definition rd_meas (st : @rd_st ptr) : nat := Z.to_nat (MAX_INPUT + 1 - zlength (rd_content st)).

Lemma read_loop_body_specP : forall X k0 fd path st,
  zlength path <= ARG_MAX_LEN -> 0 <= fd -> RDX X -> 0 <= k0 <= 1 ->
  mspecP (rd_inv X k0 st) (read_loop_body io drv_malloc drv_free read_stage fd path st)
         (fun r s mo => match r with
                        | inl st' => rd_inv X k0 st' s mo /\ (rd_meas st' < rd_meas st)%nat
                        | inr RdExit => exists X' k, own X' k s mo
                        | inr (RdDone buf content) => exists j k, (j <= 10)%nat /\ k0 <= k <= k0 + 11
                                                        /\ own ((buf, 65536 * 2 ^ Z.of_nat j) :: X) k s mo /\ zlength content <= MAX_INPUT
                        end).
Proof.
  intros X k0 fd path st Hpath Hfd HR Hk0. unfold read_loop_body.
  eapply mspecP_bind with
    (Q1 := fun g s mo => match g with
                         | None => exists X' k, own X' k s mo
                         | Some st1 => rd_inv X k0 st1 s mo /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1
                         end).
  { apply mspecP_if_pre.
    - apply mspecP_if_pre.
      + apply mspecP_pointwise. intros s0 mo0 [[(j & k & _ & _ & _ & Ho & _) _] _].
        eapply mspecP_seq; [eapply mspecP_pre; [apply Hdiag; exact I|]; intros s mo [-> ->]; exact Ho|].
        intros _. apply mspecP_ret. intros s mo Ho'. eexists _, _. exact Ho'.
      + apply mspecP_pointwise. intros s0 mo0 [[(j & k & Hj & Hcap & Hk & Ho0 & Hlen) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (pow2_le_1024 j Hj) as Hp.
        assert (Hj10 : (j < 10)%nat) by (unfold MAX_INPUT in Hlt; assert (j <> 10)%nat by (intros ->; cbn in Hcap; lia); lia).
        eapply mspecP_bind.
        { eapply mspecP_pre; [apply (malloc_specP ((rd_buf st, rd_cap st) :: X) k (rd_cap st * 2)); [lia|]|].
          - unfold FPRE. destruct (buf_counts X (rd_buf st) j Hj HR) as (B1 & B2 & B3). rewrite <- Hcap in B1, B2, B3. lia.
          - intros s mo [-> ->]. exact Ho0. }
        intros [nb|]; cbn beta iota; [| apply mspecP_false].
        apply mspecP_pure. intros _. eapply mspecP_seq.
        { eapply mspecP_pre; [apply (Hf ((nb, rd_cap st * 2) :: X) (k + 1) (rd_buf st) (rd_cap st))|].
          intros s mo Ho. eapply Hperm; [apply perm_swap| exact Ho]. }
        intros _. apply mspecP_ret. intros s mo Ho. cbn. unfold rd_inv. cbn.
        split; [| split; [reflexivity| lia]].
        exists (S j), (k + 1). rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. split; [lia|]. split; [lia|]. split; [lia|]. split; [| lia].
        replace (65536 * (2 * 2 ^ Z.of_nat j)) with (rd_cap st * 2) by lia. exact Ho.
    - apply mspecP_ret. intros s mo [(j & k & Hj & Hcap & Hk & Ho & Hlen) Hne]. apply Z.eqb_neq in Hne.
      split; [| split; [reflexivity| lia]]. exists j, k. auto 10. }
  intros [st1|]; cbn beta iota.
  2:{ retP. }
  apply mspecP_pointwise. intros s1 mo1 ((j & k & Hj & Hcap & Hk & Ho & Hlen) & Hct & Hlt).
  pose proof (pow2_le_1024 j Hj) as Hp.
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 < want <= want0 /\ want <= 65536).
  { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); lia. }
  apply mspecP_bind with (Q1 := fun a s mo => s = s1 /\ own ((rd_buf st1, rd_cap st1) :: X) k s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= want end).
  { apply mspecP_sys. intros s mo [-> ->]. split; [exact (MX_nread _ _ _ _ (Hown_mx _ _ _ _ Ho))|].                   
    intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd _ want mo1 rsp mo' evs ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|].
    cbn beta. split; [reflexivity|].
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
    { destruct a as [e|bs]; [destruct Ha as [-> _]; reflexivity|].
      destruct Ha as (p & off & _ & _ & _ & ->). reflexivity. }
    split; [eapply own_after_node; [eauto| eauto| eauto| exact I]|].
    destruct a as [e|bs]; [exact I|]. destruct Ha as (p & off & _ & _ & -> & _).
    unfold zlength. pose proof (length_file_read_le_count (Fs.fs_ino_data (m_fs mo1) p) off want ltac:(unfold zlength, MAX_INPUT in *; lia)). lia. }
  intros [e|bs]; cbn beta iota.
  - eapply mspecP_seq. { eapply mspecP_pre; [apply Hdiag; exact Hpath|]. intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspecP_ret. intros s mo Ho'. eexists _, _. exact Ho'.
  - apply mspecP_if; intros C.
    + apply mspecP_ret. intros s mo (-> & Ho' & _). exists j, k. split; [exact Hj|]. split; [lia|]. rewrite <- Hcap. split; [exact Ho'|]. rewrite Hct. unfold MAX_INPUT in *. lia.
    + apply mspecP_ret. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      split.
      * unfold rd_inv. cbn. exists j, k. split; [exact Hj|]. split; [exact Hcap|]. split; [lia|]. split; [exact Ho'|].
        rewrite zlength_app, zlength_u8s, Hct. lia.
      * unfold rd_meas. cbn. rewrite zlength_app, zlength_u8s, Hct. unfold MAX_INPUT in *. lia.
Qed.

(*        or2 (statement change): the open is the #2049 NOpenR; its nsafe needs argv[1]'s name facts (argok) and a
   free descriptor at the open (lowest_fd_none = false, a conjunct of the precondition). *)
Lemma read_all_specP : forall X k0 path, zlength path <= ARG_MAX_LEN -> RDX X -> 0 <= k0 <= 1 ->
  argok (map (Z_to_bv 8) path) ->
  mspecP (fun s mo => own X k0 s mo /\ lowest_fd_none (m_fds mo) = false) (read_all io drv_malloc drv_free read_stage path)
         (fun r s mo => match r with
                        | RdExit => exists X' k, own X' k s mo
                        | RdDone buf content => exists j k, (j <= 10)%nat /\ k0 <= k <= k0 + 11
                                                  /\ own ((buf, 65536 * 2 ^ Z.of_nat j) :: X) k s mo /\ zlength content <= MAX_INPUT
                        end).
Proof.
  intros X k0 path Hpath HR Hk0 Hok. unfold read_all.
  apply mspecP_bind with (Q1 := fun r s mo => own X k0 s mo /\ match r with SVal fd => 0 <= fd | SErr _ => True end).
  { apply mspecP_sys. intros s mo [Ho Hfree].
    split; [exact (openr_nsafe_MX mo _ (Hown_mx _ _ _ _ Ho) Hok Hfree)|]. intros rsp mo' evs Hst.                   
    destruct (Hown_minv _ _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_openr_any _ mo rsp mo' evs Hmi Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|]. cbn beta.
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo).
    { destruct a as [e|fd]; [destruct Ha as [-> _]; reflexivity|]. destruct Ha as (_ & _ & _ & ent & unpin & ->). destruct unpin; reflexivity. }
    split; [eapply own_after_openr; eauto|]. destruct a as [e|fd]; [exact I|]. lia. }
  intros [e|fd]; cbn beta iota.
  - apply mspecP_pure. intros _. eapply mspecP_seq; [apply Hdiag; exact Hpath|]. intros _. apply mspecP_ret. intros s mo Ho. eexists _, _. exact Ho.
  - apply mspecP_pure. intros Hfd. eapply mspecP_bind; [apply malloc_specP; [lia| unfold FPRE, RDX in *; lia]|]. intros [buf|]; cbn beta iota; [| apply mspecP_false].
    apply mspecP_pure. intros _.
    eapply mspecP_bind.
    + eapply mspecP_pre.
      * apply (mspecP_loop (read_loop_body io drv_malloc drv_free read_stage fd path) (rd_inv X k0)
                 (fun r s mo => match r with RdExit => exists X' k, own X' k s mo
                                | RdDone buf content => exists j k, (j <= 10)%nat /\ k0 <= k <= k0 + 11
                                    /\ own ((buf, 65536 * 2 ^ Z.of_nat j) :: X) k s mo /\ zlength content <= MAX_INPUT end)
                 rd_meas).
        { intros st. eapply mspecP_post; [apply read_loop_body_specP; [exact Hpath| exact Hfd| exact HR| exact Hk0]|].
          intros [st'|[|b c]] s mo H; exact H. }
        unfold rd_meas, READ_FUEL. cbn [rd_content]. unfold zlength. cbn [length Z.of_nat]. unfold MAX_INPUT. lia.
      * intros s mo Ho. unfold rd_inv. cbn. exists 0%nat, (k0 + 1). cbn [Z.of_nat Z.pow_pos Pos.pow]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact Ho| unfold zlength; cbn; lia].
    + intros [|buf' content]; cbn beta iota; [retP|].
      apply mspecP_pointwise. intros s1 mo1 (j & k & Hj & Hk & Ho1 & Hlen).
      eapply mspecP_bind with (Q1 := fun _ s mo => own ((buf', 65536 * 2 ^ Z.of_nat j) :: X) k s mo).
      * apply mspecP_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        exists a. split; [exact Hdec|]. cbn beta.
        assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
        { destruct a as [e|v]; [destruct Ha as (_ & -> & _); reflexivity|]. destruct Ha as (_ & _ & ->). reflexivity. }
        eapply own_after_node; [eauto| eauto| eauto| exact I].
      * intros _. apply mspecP_ret. intros s mo Ho. exists j, k. auto.
Qed.

(*        or2 (statement change): + argv[1]'s name facts and a free descriptor (read_all_specP's open) *)
Lemma main_model_specC : forall X k0 argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv -> RDX X -> 0 <= k0 <= 1 ->
  argok (map (Z_to_bv 8) (nth 1 argv [])) ->
  cspecP (fun s mo => own X k0 s mo /\ lowest_fd_none (m_fds mo) = false)
         (DriverC.main_model io drv_malloc drv_free read_stage alloc_init run alloc_count argv)
         (fun _ s mo => exists X' k, own X' k s mo).
Proof.
  intros X k0 argv Hargv HR Hk0 Hok. unfold DriverC.main_model.
  assert (Hnth : forall i, zlength (nth i argv []) <= ARG_MAX_LEN).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength, ARG_MAX_LEN; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply cspecP_if; intros _.
  { apply cspecP_lift. eapply mspecP_pre; [| intros s mo [Ho _]; exact Ho].
    eapply mspecP_seq; [apply Hdiag; cbn; apply Hnth|]. intros _. apply mspecP_ret. intros s mo Ho. eexists _, _; exact Ho. }
  eapply cspecP_bind; [apply cspecP_lift; apply (read_all_specP X k0); [apply Hnth| exact HR| exact Hk0| exact Hok]|].
  intros [|buf content]; cbn beta iota; [apply cspecP_ret; intros s mo H; exact H|].
  apply cspecP_exI. intros j. apply cspecP_exI. intros k. apply cspecP_pure_l. intros Hj. apply cspecP_pure_l. intros Hk. apply cspecP_pure. intros Hlen.
  set (cap := 65536 * 2 ^ Z.of_nat j).
  apply cspecP_if; intros _.
  { apply cspecP_lift. eapply mspecP_seq; [apply Hdiag; exact I|]. intros _. eapply mspecP_seq; [apply Hf|]. intros _. apply mspecP_ret. intros s mo Ho; eexists _, _; exact Ho. }
  apply cspecP_if; intros _.
  { apply cspecP_lift. eapply mspecP_seq; [apply Hdiag; exact I|]. intros _. eapply mspecP_seq; [apply Hf|]. intros _. apply mspecP_ret. intros s mo Ho; eexists _, _; exact Ho. }
  eapply cspecP_seq; [apply cspecP_lift; apply Hinit|]. intros _.
  eapply cspecP_bind.
  { apply Hrun; [pose proof (zlength_skipn_le (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content); lia|].
    unfold TR_ENTRY. destruct (buf_counts X buf j Hj HR) as (B1 & B2 & B3). fold cap in B1, B2, B3. lia. }
  intros status. apply cspecP_exI. intros LK. apply cspecP_exI. intros k'. apply cspecP_pure. intros Hk'.
  eapply cspecP_seq with (R := own ((buf, cap) :: LK ++ X) k').
  { apply cspecP_lift. eapply mspecP_pre with (P := own ((buf, cap) :: LK ++ X) k').
    2:{ intros s mo Ho. eapply Hperm; [| exact Ho]. symmetry. apply Permutation_middle. }
    destruct (Z.testbit _ 15); [| retP].
    eapply mspecP_seq; [apply Hcount|]. intros n. retP. }
  intros status'. eapply cspecP_seq; [apply cspecP_lift; apply Hf|]. intros _. apply cspecP_ret. intros s mo Ho. eexists _, _. exact Ho.
Qed.

Lemma exit_model_specC : forall code,
  cspecP (fun s mo => exists X k, own X k s mo) (DriverC.exit_model io code) (fun _ _ _ => False).
Proof.
  intros code. unfold DriverC.exit_model. apply cspecP_lift. unfold exit_model.
  eapply mspecP_seq with (R := fun s mo => exists X k, own X k s mo).
  - apply mspecP_exI. intros X. apply mspecP_exI. intros k. eapply mspecP_post; [apply Hexit|]. intros a s mo Ho. eexists _, _. exact Ho.
  - intros _. apply mspecP_sys. intros s mo _. split; [exact I|]. intros rsp mo' evs Hst. destruct (nstep_exit_none _ _ _ _ _ Hst).
Qed.
End DriverSpecC.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Local Notation STOTP := (STOT (St:=PState) nstep (fun R0 => texit (R:=R0) nstep nexit)).

Record fkit : Type := mkFK {
  fk_F : list (bptr * Z) -> Z -> mstate -> Prop;
  fk_init : forall resv atop, 0 < atop <= atop_hi -> fk_F [] 0 (strip (minit 0 resv atop));
  fk_perm : forall X Y k cs, Permutation X Y -> fk_F X k cs -> fk_F Y k cs;
  fk_kle : forall X k k' cs, k <= k' -> fk_F X k cs -> fk_F X k' cs;
  fk_m : forall (G : PState -> Model -> Prop) X k n s0, frame_ok G -> 0 <= n <= 2^62 -> FPRE X k n ->
    mspecP (fun s mo => s = s0 /\ (OWN (map fst X) G s mo /\ fk_F X k (ps_m s))) (raw_malloc n)
           (fun r s mo => match r with
                          | Some p => (OWN (p :: map fst X) G s mo /\ fk_F ((p, n) :: X) (k + 1) (ps_m s)) /\ n < 2^63 /\ (KREQ n -> fresh_topb s0 s p = true)
                          | None => False
                          end);
  fk_f : forall (G : PState -> Model -> Prop) X k p n, frame_ok G ->
    mspecP (fun s mo => OWN (p :: map fst X) G s mo /\ fk_F ((p, n) :: X) k (ps_m s)) (raw_free p) (fun _ s mo => OWN (map fst X) G s mo /\ fk_F X k (ps_m s));
  fk_stot_m : forall (G : PState -> Model -> Prop) X k n s mo, frame_ok G -> OWN (map fst X) G s mo -> fk_F X k (ps_m s) ->
    0 <= n -> size_overflows n = false -> FPRE X k n -> tglob nstep PhiP (raw_malloc n s) mo ->
    STOTP (raw_malloc n s) mo
          (fun r s' mo' => exists p, r = Some p /\ OWN (p :: map fst X) G s' mo' /\ fk_F ((p, n) :: X) (k + 1) (ps_m s') /\ n < 2^63
                           /\ (KREQ n -> fresh_topb s s' p = true)
                           /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo);
  fk_stot_f : forall (G : PState -> Model -> Prop) X k p n s mo, frame_ok G -> OWN (p :: map fst X) G s mo -> fk_F ((p, n) :: X) k (ps_m s) ->
    tglob nstep PhiP (raw_free p s) mo ->
    STOTP (raw_free p s) mo
          (fun _ s' mo' => OWN (map fst X) G s' mo' /\ fk_F X k (ps_m s') /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo)
}.

(* [comment removed for export] *)
Lemma mspecP_keeps {B A} (f : PState -> B) (R : B -> Prop) (P : assn PState) (m : Monad.M PState A) (Q : A -> assn PState) :
  mspecP P m Q -> keeps f m -> mspecP (fun s mo => P s mo /\ R (f s)) m (fun a s mo => Q a s mo /\ R (f s)).
Proof.
  intros Hm Hk s mo [HP HR]. eapply etwfP_mono; [apply (etwfP_tall (m s) mo _ _ (Hm s mo HP) (Hk s))|].
  intros [a s'] mo' [H1 H2]; cbn in *. rewrite H2. auto.
Qed.

Section Kit.
Variable FM : flush_model.
Variable K : fkit.

(* [comment removed for export] *)
Definition own (X : list (bptr * Z)) (k : Z) : assn PState := fun s mo => GI (map fst X) s mo /\ fk_F K X k (ps_m s).

Lemma own_perm : forall X Y k s mo, Permutation X Y -> own X k s mo -> own Y k s mo.
Proof. intros X Y k s mo HP [HG HF]. split; [eapply GI_perm; [apply Permutation_map; exact HP| exact HG]| eapply (fk_perm K); [exact HP| exact HF]]. Qed.
Lemma own_kle : forall X k k' s mo, k <= k' -> own X k s mo -> own X k' s mo.
Proof. intros X k k' s mo Hk [HG HF]. split; [exact HG| eapply (fk_kle K); [exact Hk| exact HF]]. Qed.
Lemma own_minv : forall X k s mo, own X k s mo -> minv mo /\ m_halted mo = None.
Proof. intros X k s mo [HG _]. exact (GI_minv _ _ _ HG). Qed.
(*        or2: + MX of the new model (GI_fds) *)
Lemma own_fds : forall X k s mo mo', own X k s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> MX mo' -> own X k s mo'.
Proof. intros X k s mo mo' [HG HF] E M H HM. split; [eapply GI_fds; eauto| exact HF]. Qed.
Lemma own_mx : forall X k s mo, own X k s mo -> MX mo.
Proof. intros X k s mo [HG _]. exact (GI_mx _ _ _ HG). Qed.

Lemma own_m : forall X k n s0, 0 <= n <= 2^62 -> FPRE X k n ->
  mspecP (fun s mo => s = s0 /\ own X k s mo) (raw_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) (k + 1) s mo /\ n < 2^63 /\ (KREQ n -> fresh_topb s0 s p = true) | None => False end).
Proof.
  intros X k n s0 Hn HF. unfold own, GI. eapply mspecP_post; [apply (fk_m K Gso X k n s0 frame_ok_Gso Hn HF)|].
  cbv beta. intros [p|] s mo H; [| exact H]. cbn [map fst]. exact H.
Qed.
Lemma own_f : forall X k p n, mspecP (own ((p, n) :: X) k) (raw_free p) (fun _ => own X k).
Proof. intros X k p n. unfold own, GI. cbn [map fst]. apply (fk_f K Gso X k p n frame_ok_Gso). Qed.

(* [comment removed for export] *)
Local Ltac lift_keeps L KP := intros; unfold own; eapply mspecP_post;
  [apply (mspecP_keeps ps_m (fk_F K _ _)); [apply mspec_mspecP; apply L; assumption| KP]| cbv beta; intros ? ? ? [H1 H2]; split; [exact H1| exact H2]].

Lemma stderr_pieces_keeps : forall ps buf, keeps ps_m (stderr_pieces (St:=PState) buf ps).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply keeps_ret|].
  apply keeps_if; [| apply IH]. apply keeps_bind; [apply (stdio_write_k ps_m)| intros; apply IH].
Qed.
Lemma stderr_fprintf_keeps : forall ps, keeps ps_m (stderr_fprintf (St:=PState) ps).
Proof. intros ps. unfold stderr_fprintf. apply keeps_bind; [apply stderr_pieces_keeps|]. intros buf. apply (stdio_write_k ps_m). Qed.
Lemma stderr_fwrite_keeps : forall bs, keeps ps_m (stderr_fwrite (St:=PState) bs).
Proof. intros bs. unfold stderr_fwrite. apply keeps_if; [apply (stdio_write_k ps_m)| apply keeps_ret]. Qed.
Lemma s_diag_keeps : forall d, keeps ps_m (s_diag (St:=PState) d).
Proof. intros d. destruct d; cbn [s_diag]; first [apply stderr_fprintf_keeps| apply stderr_fwrite_keeps]. Qed.

Lemma own_diag : forall X k d, diag_ok d -> mspecP (own X k) (io_diag io d) (fun _ => own X k).
Proof. lift_keeps s_diag_GI ltac:(apply s_diag_keeps). Qed.
Lemma own_emit : forall X k v, mspecP (own X k) (io_emit io v) (fun _ => own X k).
Proof. lift_keeps s_emit_GI ltac:(apply (s_emit_k ps_m); intros; reflexivity). Qed.
Lemma own_exit : forall X k, mspecP (own X k) (io_exit io) (fun _ => own X k).
Proof. lift_keeps stdout_exit_flush_GI ltac:(apply (stdout_exit_flush_k ps_m); intros; reflexivity). Qed.
Lemma own_fpr : forall X k ps, Forall (fun p => zlength p <= TargetSafeC.PIECE_MAX) ps -> mspecP (own X k) (stderr_fprintf ps) (fun _ => own X k).
Proof. lift_keeps stderr_fprintf_GI ltac:(apply stderr_fprintf_keeps). Qed.
Lemma own_fwr : forall X k bs, zlength bs <= TargetSafeC.PIECE_MAX -> mspecP (own X k) (stderr_fwrite bs) (fun _ => own X k).
Proof. lift_keeps stderr_fwrite_GI ltac:(apply stderr_fwrite_keeps). Qed.
Lemma own_init_alloc : forall X k bm, mspecP (own X k) (alloc_init bm) (fun _ => own X k).
Proof. intros X k bm. unfold alloc_init, Adapter.target_alloc_init. apply mspecP_ret. intros s mo H; exact H. Qed.
Lemma own_count : forall X k, mspecP (own X k) alloc_count (fun _ => own X k).
Proof. intros X k. unfold alloc_count, Adapter.target_alloc_count. apply mspecP_ret. intros s mo H; exact H. Qed.
Lemma own_startup : forall X k, mspecP (own X k) startup (fun _ => own X k).
Proof. lift_keeps startup_GI ltac:(unfold startup; keeps_tac). Qed.

(*        or2: the startup (set_tid) keeps the descriptors, so a free one stays free for main's open *)
Lemma own_startup_fd : forall X k,
  mspecP (fun s mo => own X k s mo /\ lowest_fd_none (m_fds mo) = false) startup
         (fun _ s mo => own X k s mo /\ lowest_fd_none (m_fds mo) = false).
Proof.
  intros X k. unfold startup. eapply mspecP_seq; [|intros _; apply mspecP_ret; intros s mo H; exact H].
  apply mspecP_sys. intros s mo [[HG HF] Hf]. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (GI_minv _ _ _ HG) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|].
  assert (Hvm : m_vmmaps mo' = m_vmmaps mo) by (destruct Hmo as [[_ ->]|[_ ->]]; reflexivity).
  assert (Hfd : m_fds mo' = m_fds mo) by (destruct Hmo as [[_ ->]|[_ ->]]; reflexivity).
  split; [split; [eapply GI_after_node; [exact HG| exact Hst| exact Hvm| exact I]| exact HF]| rewrite Hfd; exact Hf].
Qed.

(* port727 (      ; row 2's form of GI_init carried through, CHANGE-LIST 61): the launch's model is
   [with_vdso v (init_model ..)], and GI_init takes the 2^33 image bound, mmap_base_min <= mbase and the
   launch's channel reader (all three APPENDED); Spec/ModelOKC.prog_model_ok_D discharges them. *)
Lemma own_init : forall segs brk0 mbase sp lim inp atop v,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi -> atop = bv_unsigned sp - stack_max_size ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase ->
  in_channel_reader inp = true -> valid_image inp ->   (*        sp1: #2049 minv_init *)
  own [] 0 (ps_init (reservedZ segs) atop) (with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
Proof.
  intros segs brk0 mbase sp lim inp atop v Hbrk Hpos Hsp Eatop Hceil Hlow Hmb Hrdr Hvim. split; [eapply GI_init; eauto|].
  cbn [ps_m ps_init]. apply (fk_init K).
  pose proof alloc_ceiling_lo_val. unfold atop_hi, sp_window_lo, sp_window_hi, stack_max_size in *. lia.
Qed.

Lemma runC_P : forall X k cfg payload, zlength payload <= MAX_INPUT -> TR_ENTRY X k ->
  cspecP (own X k) (runC FM cfg payload) (fun _ s mo => exists LK k', own (LK ++ X) k' s mo /\ 0 <= k').
Proof.
  intros X k cfg payload HL HT. unfold runC, fuzz_oneC.
  apply (target_run_spec FM raw_malloc raw_free fresh_topb (io_emit io) own own_m own_f own_perm own_emit own_fpr own_fwr); [| exact HT].
  unfold MAX_INPUT in HL. lia.
Qed.

Lemma own_m_weak : forall X k n s0, 0 <= n <= 2^62 -> FPRE X k n ->
  mspecP (fun s mo => s = s0 /\ own X k s mo) (raw_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) (k + 1) s mo /\ n < 2^63 | None => False end).
Proof.
  intros X k n s0 Hn HF. eapply mspecP_post; [apply (own_m X k n s0 Hn HF)|]. cbv beta. intros [p|] s mo H; [| exact H].
  destruct H as (H1 & H2 & _). split; [exact H1| exact H2].
Qed.

(* [comment removed for export] *)
(*        or2 (statement change): + argv[1]'s name facts and a free descriptor at the launch (main's open) *)
Theorem prog_withC_P : forall rs argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv -> argok (map (Z_to_bv 8) (nth 1 argv [])) ->
  cspecP (fun s mo => own [] 0 s mo /\ lowest_fd_none (m_fds mo) = false) (prog_withC FM rs argv) (fun _ _ _ => False).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_ModelInvC ()) [] "##N2p%1p%2p'2g0000S10g000NS11Q11Q10O1O1g000n!s5'!s-'g001OS12g001kQ10f0O2S13g0033O2i201apB0120f0O3g004Ag005IS14Q!t2$5eg006Hg006fS15Q!s%$g007KS16O1O1S17!s,%8!t;$80Q!s0'V!tR-92g009QO1f1g00:0S19!u+%4O4!sG$:Pg00;[S1:g00<dS1;g00=DS1<g00=iQ1:Q!s9$>oS1=O3!s3%@5!s>$0Q!sL$A<Q!sd$BHS1>g00CQS1?g00DRS1@g00EaS1Af4g00FnS1Bg00H7S1Cp,2FM!tR$I;S1Df3O:S1E!ut%JE!t/$?f0O3i214code!vM$1S1FO5pB0000!tD%KQS1Gg00LGS1Hg00LbS1IQ19g00MmS1JQ1>Q1!wC$KO1S1Lg00NMS1Mf1f0O4g00NkS1Ng00OES1Og00Oeg00Phf!xJ'Q\O!wx$22mo!tR$2i231s!s1$3S1PQ1PQ1<!t~$Gg00R<!tl%!s+/S1Qg00RY!vl%!sW$=!s/%!sF%g00SeQ1LQ1MO2O6!w'%U;!w'+Q1EQ1F!s^$0!t7+VGS1R!xY$!uO$SQ1SQ1R!sH$0Q1If1f0f3f2O4i241k!t}$4O2i252X'!s4$5O2!uF%!uA%!vs'Qg00Va!t5$>Q1?Q1@Q1Af4Q1BQ!w{+Q1DQ1Ig00X5g00YGg00ZT!tO$0g00[dg00\of!zA%^9f3f2!w5%!t2%i261d!tC$6!te%i271X!s1$7g00_Ig00`_S1!sx&!s%$!|l'2Q!|S$b0O2g00c:Q1>f4f3!|R$dHf5f4!t<+6!wI/i287payloa!tH%8i293cfg!s3$9!tU%!tP+eVg00ff!tM':Q1GQ1I!u=,S1UQ!z'$h5S1VQ14Q1KQ!{b$i:S1W!z1,Xf4O4S1Yg00iWS1Z!su%g00j4S1[!t''Mf2O4O3S1\f1O3S1]g00jTp,1Kf4f3g00k\S1^Q1\O1O4Q!t?-Q1Xf5O4S1_Q!t&'Q!s}/3!s}%`f2O3Q1T!v:-5f1n20010!s#$12!s-%!zs,!y+/!v8+!v-1UQ1]pB1!sV$1!sV$1!sV$1!sV$1!sV7HQ1Rg00laS1aQ1a!vb%mfQ1^Q1`O1f0O2!s:%nmf0g0101!s>%2O3g0118g011QS1b!uw$JQ1b!w,&c!s1$W!s7,dQ1_O4S1eg012V!~%$3O2O2i2:1L!uC$:!t9&13\S1fQ!sz&!so%dQ1YO4O2S1gg0148S1hQ!wb$2S1iO2S1j!uA$!s\%eO2Q1hQ!w'$2S1kO2!zC05S1lf0n21!w2cj!w2UgQ1iQ1kQ!tP%!x\di!tPSg015>g016F!zz%1g017LS1mf1O1Q1mf2O1!tkk!sz$!toAf0i2;2H2pB212;i2<2H1!s2$<i2=2H0!s2$=i2>1H!s1$>!#78$f3f2g018QS1n!tB$M!s+$HQ1NQ10f0Q1MO3S1o!s9+g018oS1p!~p$1:8S1qg01:VS1rQ15Q1rQ!s/0!s%86O1!s$/S1s!s,%t!s<1uQ1q!#>Y$!se15!s;-!s/+7!sz1!sl,v!s/'wQ1LO4S1x!uJ$!uD%Q!u?$!t6$!u55t!sq3y!t_1v!s@,z!t&&{!vN&|!}F%?1z!x@$?Q!v|7!s5$!sU$}!s:$oQ!s^%!sY:}!s+'o!sK/9g01;;S1~!#B|%~!zG$;gS20!#A]%1<ES2!#Aj&1<cS22g01=GS23!s;'>2S24Q1;Q1;g01>QS25g01?1S26Q!sL&Q!sG'Q!sB%US27!x}%@@S28!ty%O2S29g01@cQ29O4g01AJS2:O7S2;Q22!sr7Q2;Q2;O7O7g01Aj!sI,5O2S2<g01BLf0!zc$C>Q1Og01CXS2=O2!vc$Og01D8f0f2O2Q2=O3dg01Dd!t]%f1O3O4S2>i2@4__ff!{`$@i2A8__varmap!s8$Ai2B5__wit!s5$B!w51}O2O2f0i2C7__arith!sL$CQ1{g01ECS2?!yZ$yQ1zO3O6Q1xQ!s9&uQ1w!s9%!y}8r!{%1!s++!|-2!zC02@!{|45Q!|O%!sJ,A!zM$!tT&2@Q2AO3O6g01FP!tV$LO2eQ19Q!yL/Q!yG&Q!yB&!wv<!y%8Q!x|$Q!xl$GWS2B!xo$Q2:O7!sXCQ2BQ!yW&q!ur%2!s`&O7Q2<Q2>!w}%!wq%!wh-2!|O&2!s1'!se+2f!#5F$Cf1OK!zd%H>!#C{,Ig01IR!#A|%121O:i2D2_H!s4$DO:g01Jb!sV$<Q1Pg01Kip,2FMf3!#?S$QO5ei2E3Ho!#EQ$Ei2F5Hargv!s5$Fi2G4!s4+Gi2H2r!#Gy$Ho").
Qed.

(* [comment removed for export] *)
Corollary prog_withD_P : forall D rs argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv -> argok (map (Z_to_bv 8) (nth 1 argv [])) ->
  mspecP (fun s mo => own [] 0 s mo /\ lowest_fd_none (m_fds mo) = false) (prog_withD FM D rs argv) (fun _ _ _ => False).
Proof. intros D rs argv Hargv Hok. unfold prog_withD. apply cspecP_RES. apply prog_withC_P; [exact Hargv| exact Hok]. Qed.
End Kit.
