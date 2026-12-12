(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(* unit-d            (          s1;           's r9 lock receipt names unit-d for the cli cap): the round-trip
   driver's model and its input cap. The graded round-trip binary's driver is    's cli.c with the pin
                      = 29: MAX_INPUT = 2^29 (cli.c l.104-110), and l.175 refuses a full buffer whose capacity is at
   least MAX_INPUT. Spec/Driver.main_model is the same driver at the compress binary's pin, 2^26, as a global constant;
   here the cap is a Section parameter [max_input], and [MAX_INPUT_RT] is the round-trip's 2^29.
   - [read_loop_body_rt] / [read_all_rt] / [main_model_rt]: Spec/Driver's read_loop_body / read_all / main_model with
     MAX_INPUT replaced by [max_input] (READ_FUEL likewise); every other line is Spec/Driver's.
   - [Mall P m]: every Ok leaf of [m] from every state satisfies [P] (Unr leaves are not results).
   - THE CAP: [read_all_rt_cap]: when read_all ends with the file's content, its length is below [max_input]
     (the buffer starts at 65536 = 2^16 and doubles only while below the cap, so capacities are powers of two
     <= max_input, and EOF comes strictly below the capacity: a full buffer at the cap is refused).
     [main_model_rt_capped] (and [main_model_rt_capped_rt] at 2^29): so main_model_rt equals itself with [run]
     guarded by the cap ([run_capped]: run below the cap, munr at or above it), i.e. it runs [run] only on a payload
     below max_input. A main walk can then call the target's spec with `zlength payload < max_input` in hand.
     (The bind congruence uses functional_extensionality_dep.) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool String FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.PropExec asan_agrees.Lib.MState asan_agrees.Lib.Mem asan_agrees.Lib.Exec asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Monad asan_agrees.Spec.Stdio asan_agrees.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec Require Prog.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(**     cli.c at the round-trip target's pin                    = 29 *)
Definition MAX_INPUT_RT : Z := 67108864.

Lemma MAX_INPUT_RT_pow : MAX_INPUT_RT = 2 ^ 26.
Proof. reflexivity. Qed.

(** ** 1. Every Ok leaf satisfies P *)
Section All.
Context {St : Type}.

Fixpoint tall {R} (P : R -> Prop) (t : itree node R) : Prop :=
  match t with
  | Ret r => P r
  | Vis _ k => forall rsp, tall P (k rsp)
  | Pick k => forall bs, tall P (k bs)
  end.

Definition okP {A} (P : A -> Prop) (e : exc (A * St)) : Prop :=
  match e with Unr => True | Ok p => P (fst p) end.

Definition Mall {A} (P : A -> Prop) (m : M St A) : Prop := forall s, tall (okP P) (m s).

Lemma tall_bind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (t : itree node A) (f : A -> itree node B),
  tall P t -> (forall a, P a -> tall Q (f a)) -> tall Q (bind node t f).
Proof.
  intros A B P Q t f. induction t as [r|n k IH|k IH]; cbn; intros H F.
  - exact (F r H).
  - intros rsp. exact (IH rsp (H rsp) F).
  - intros bs. exact (IH bs (H bs) F).
Qed.

Lemma tall_true : forall {R} (t : itree node R), tall (fun _ => True) t.
Proof. intros R t. induction t; cbn; auto. Qed.

Lemma tall_mono : forall {R} (P Q : R -> Prop) (t : itree node R), (forall r, P r -> Q r) -> tall P t -> tall Q t.
Proof. intros R P Q t PQ. induction t; cbn; auto. Qed.

Lemma Mall_true : forall {A} (m : M St A), Mall (fun _ => True) m.
Proof.
  intros A m s. apply (tall_mono (fun _ => True)); [|apply tall_true]. intros [|p] _; exact I.
Qed.

Lemma Mall_mono : forall {A} (P Q : A -> Prop) (m : M St A), (forall a, P a -> Q a) -> Mall P m -> Mall Q m.
Proof.
  intros A P Q m PQ H s. apply (tall_mono (okP P)); [|exact (H s)]. intros [|p]; cbn; auto.
Qed.

Lemma Mall_ret : forall {A} (P : A -> Prop) (a : A), P a -> Mall P (mret a).
Proof. intros A P a H s. exact H. Qed.

Lemma Mall_unr : forall {A} (P : A -> Prop), Mall P (munr (A:=A)).
Proof. intros A P s. exact I. Qed.

Lemma Mall_bind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (m : M St A) (f : A -> M St B),
  Mall P m -> (forall a, P a -> Mall Q (f a)) -> Mall Q (mbind m f).
Proof.
  intros A B P Q m f H F s. unfold mbind, ebind.
  apply (tall_bind (okP P)); [exact (H s)|].
  intros [|[a s']] Ha; cbn in *; [exact I|]. exact (F a Ha s').
Qed.

Lemma Mall_sys : forall {A} n (dec : resp -> option A), Mall (fun a => exists r, dec r = Some a) (msys n dec).
Proof.
  intros A n dec s. unfold msys, enode. cbn. intros rsp.
  destruct (dec rsp) as [a|] eqn:E; cbn; [exists rsp; exact E| exact I].
Qed.

Lemma Mall_loop : forall {X R} (I : X -> Prop) (Q : R -> Prop) (body : X -> M St (X + R)) fuel x,
  (forall x, I x -> Mall (fun y => match y with inl x' => I x' | inr r => Q r end) (body x)) ->
  I x -> Mall Q (mloop fuel body x).
Proof.
  intros X R I Q body fuel. induction fuel as [|fuel IH]; intros x B Hx; cbn [mloop].
  - apply Mall_unr.
  - apply (Mall_bind _ _ _ _ (B x Hx)). intros [x'|r] H; [exact (IH x' B H)| exact (Mall_ret _ _ H)].
Qed.
End All.

(** ** 2. The driver at a cap [max_input] (Spec/Driver's text, MAX_INPUT replaced) *)
Section DriverRt.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> M St unit.
Variable run : Z -> list Z -> M St Z.
Variable alloc_count : M St Z.
Variable max_input : Z.

Definition read_loop_body_rt (fd : Z) (path : list Z) (st : @rd_st ptr) : M St (@rd_st ptr + @rd_result ptr) :=
  let len := zlength (rd_content st) in

  g <- (if len =? rd_cap st then
          if max_input <=? rd_cap st then
            io_diag io DTooBig ;;; mret None
          else
            nb <- drv_malloc (rd_cap st * 2) ;;
            match nb with
            | None => io_diag io DOom ;;; mret None
            | Some nb' => drv_free (rd_buf st) ;;;
                          mret (Some (mkRd nb' (rd_cap st * 2) (rd_content st)))
            end
        else mret (Some st)) ;;
  match g with
  | None => mret (inr RdExit)
  | Some st1 =>
      s <- mget ;;
      let buf := read_stage in
      let cnt := Z.min (rd_cap st1 - len) 65536 in
      a <- msys (NRead fd buf cnt) (dec_read buf cnt) ;;
      match a with
      | RdErr _ => io_diag io (DReadError path) ;;; mret (inr RdExit)
      | RdData bs =>
          if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
          else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
      end
  end.

Definition READ_FUEL_rt : nat := Z.to_nat (max_input + 16).

Definition read_all_rt (path : list Z) : M St (@rd_result ptr) :=
  r <- msys (NOpenR (map (Z_to_bv 8) path)) dec_open ;;
  match r with
  | SErr _ => io_diag io (DCannotOpen path) ;;; mret RdExit
  | SVal fd =>
      b <- drv_malloc 65536 ;;
      match b with
      | None => io_diag io DOom ;;; mret RdExit
      | Some buf =>
          res <- mloop READ_FUEL_rt (read_loop_body_rt fd path) (mkRd buf 65536 []) ;;
          match res with
          | RdExit => mret RdExit
          | RdDone buf' content => _ <- msys (NClose fd) dec_close ;; mret (RdDone buf' content)
          end
      end
  end.

Definition main_model_rt (argv : list (list Z)) : M St Z :=
  if negb (Z.of_nat (length argv) =? 2) then
    io_diag io (DUsage (nth 0 argv [])) ;;; mret 2
  else
    ra <- read_all_rt (nth 1 argv []) ;;
    match ra with
    | RdExit => mret 2
    | RdDone buf content =>
        let len := zlength content in
        if len <? HDR_MIN then io_diag io DShortHdr ;;; drv_free buf ;;; mret 2
        else
          let cfg_word := le16 content in
          let count_allocs := Z.testbit cfg_word 15 in
          let config_len := Z.land cfg_word 0x7fff in
          if len <? HDR_MIN + config_len then io_diag io DCfgOverrun ;;; drv_free buf ;;; mret 2
          else
            let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
            let payload := skipn (Z.to_nat (6 + config_len)) content in
            let cfg := if 0 <? config_len then znth content 2 else 0 in
            alloc_init bitmap ;;;
            status <- run cfg payload ;;
            status' <- (if count_allocs then
                          n <- alloc_count ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                        else mret status) ;;
            drv_free buf ;;;
            mret status'
    end.

(** ** 3. The cap *)
Hypothesis HMAX : exists k, max_input = 2 ^ k /\ 16 <= k.

Definition rd_inv (st : @rd_st ptr) : Prop :=
  zlength (rd_content st) <= rd_cap st /\ rd_cap st <= max_input /\ exists j, rd_cap st = 2 ^ j /\ 16 <= j.

Definition rd_capQ (r : @rd_result ptr) : Prop :=
  match r with RdExit => True | RdDone _ content => zlength content < max_input end.

Lemma pow2_double_le : forall j k, 2 ^ j < 2 ^ k -> 0 <= j -> 0 <= k -> 2 ^ (j + 1) <= 2 ^ k.
Proof.
  intros j k H Hj Hk. apply Z.pow_le_mono_r; [lia|].
  destruct (Z.lt_ge_cases j k) as [L|L]; [lia|].
  exfalso. pose proof (Z.pow_le_mono_r 2 k j ltac:(lia) L). lia.
Qed.

Lemma read_loop_body_rt_cap : forall fd path st, rd_inv st ->
  Mall (fun y => match y with inl st' => rd_inv st' | inr r => rd_capQ r end) (read_loop_body_rt fd path st).
Proof.
  intros fd path st (L & C & j & Ej & Hj). destruct HMAX as (k & Ek & Hk).
  unfold read_loop_body_rt. cbv zeta.
  apply (Mall_bind (fun g : option (@rd_st ptr) => match g with
                       | None => True
                       | Some st1 => rd_inv st1 /\ rd_content st1 = rd_content st
                                     /\ zlength (rd_content st) < rd_cap st1 end)).
  - destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [E|NE].
    + destruct (Z.leb_spec max_input (rd_cap st)) as [M1|M1].
      * apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros _ _. apply Mall_ret. exact I.
      * apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros [nb'|] _.
        -- apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros _ _. apply Mall_ret.
           assert (D : rd_cap st * 2 <= max_input).
           { rewrite Ej, Ek in *. replace (2 ^ j * 2) with (2 ^ (j + 1)) by (rewrite Z.pow_add_r by lia; lia).
             apply pow2_double_le; lia. }
           assert (P2 : 0 < rd_cap st) by (rewrite Ej; apply Z.pow_pos_nonneg; lia).
           unfold rd_inv. cbn [rd_content rd_cap].
           split; [split; [lia| split; [exact D| exists (j + 1); split; [rewrite Ej, Z.pow_add_r by lia; lia| lia]]]|].
           split; [reflexivity|lia].
        -- apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros _ _. apply Mall_ret. exact I.
    + apply Mall_ret. split; [split; [lia| split; [lia| exists j; split; [exact Ej| exact Hj]]]|].
      split; [reflexivity|lia].
  - intros [st1|] H; [|apply Mall_ret; exact I].
    destruct H as ((L1 & C1 & j1 & Ej1 & Hj1) & EC & LT).
    apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros s _.
    apply (Mall_bind (fun a => exists r, dec_read read_stage (Z.min (rd_cap st1 - zlength (rd_content st)) 65536) r = Some a));
      [apply Mall_sys|].
    intros [e|bs] (r & Hr).
    + apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros _ _. apply Mall_ret. exact I.
    + destruct (Nat.eqb_spec (length bs) 0) as [B0|B0].
      * apply Mall_ret. cbn [rd_capQ]. rewrite EC. lia.
      * apply Mall_ret.
        assert (LB : Z.of_nat (length bs) <= Z.min (rd_cap st1 - zlength (rd_content st)) 65536).
        { unfold dec_read in Hr.
          destruct r as [rv [|[a0 bs0] [|]] [|] [|] [|] [|]]; try discriminate Hr.
          - destruct (errno_of rv); [discriminate Hr|]. destruct (bv_unsigned rv =? 0); [|discriminate Hr].
            injection Hr as <-. cbn. lia.
          - destruct (bv_eqb a0 (Z_to_bv 64 read_stage) && (1 <=? Z.of_nat (length bs0))
                      && (Z.of_nat (length bs0) <=? Z.min (rd_cap st1 - zlength (rd_content st)) 65536)
                      && (bv_unsigned rv =? Z.of_nat (length bs0))) eqn:Ec; [|discriminate Hr].
            injection Hr as <-. apply andb_prop in Ec as (Ec & _). apply andb_prop in Ec as (_ & Ec).
            apply Z.leb_le in Ec. exact Ec. }
        unfold rd_inv. cbn [rd_content rd_cap]. split; [|split; [lia| exists j1; split; [exact Ej1| exact Hj1]]].
        unfold u8s_of_bytes. rewrite EC in *. unfold zlength in *. rewrite length_app, length_map. lia.
Qed.

Theorem read_all_rt_cap : forall path, Mall rd_capQ (read_all_rt path).
Proof.
  intros path. destruct HMAX as (k & Ek & Hk).
  unfold read_all_rt.
  apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros [e|fd] _.
  - apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros _ _. apply Mall_ret. exact I.
  - apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros [buf|] _.
    + apply (Mall_bind rd_capQ).
      * apply (Mall_loop rd_inv); [exact (read_loop_body_rt_cap fd path)|].
        unfold rd_inv. cbn [rd_content rd_cap]. split; [unfold zlength; cbn; lia|]. split.
        -- rewrite Ek. change 65536 with (2 ^ 16). apply Z.pow_le_mono_r; lia.
        -- exists 16. split; [reflexivity| lia].
      * intros [|buf' content] H; [apply Mall_ret; exact I|].
        apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros _ _. apply Mall_ret. exact H.
    + apply (Mall_bind (fun _ => True)); [apply Mall_true|]. intros _ _. apply Mall_ret. exact I.
Qed.

End DriverRt.

(** ** 4. The cap at [run]: main_model_rt runs [run] only on a payload below the cap, so it equals itself with
    [run] guarded by the cap (the guard's other side, munr, is never reached) *)
Section Bind.
Context {St : Type}.

Lemma tall_bind_ext : forall {A B} (P : A -> Prop) (t : itree node A) (f g : A -> itree node B),
  tall P t -> (forall a, P a -> f a = g a) -> bind node t f = bind node t g.
Proof.
  intros A B P t f g. induction t as [r|n k IH|k IH]; cbn; intros H E.
  - exact (E r H).
  - f_equal. apply functional_extensionality. intros rsp. exact (IH rsp (H rsp) E).
  - f_equal. apply functional_extensionality. intros bs. exact (IH bs (H bs) E).
Qed.

Lemma Mall_bind_ext : forall {A B} (P : A -> Prop) (m : M St A) (f g : A -> M St B),
  Mall P m -> (forall a, P a -> f a = g a) -> mbind m f = mbind m g.
Proof.
  intros A B P m f g H E. apply functional_extensionality. intros s. unfold mbind, ebind.
  apply (tall_bind_ext (okP P) _ _ _ (H s)).
  intros [|[a s']] Ha; cbn in *; [reflexivity|]. rewrite (E a Ha). reflexivity.
Qed.
End Bind.

Definition run_capped {St : Type} (max_input : Z) (run : Z -> list Z -> M St Z) : Z -> list Z -> M St Z :=
  fun cfg payload => if zlength payload <? max_input then run cfg payload else munr.

Lemma zlength_skipn_le : forall {A} (n : nat) (l : list A), zlength (skipn n l) <= zlength l.
Proof. intros A n l. unfold zlength. rewrite length_skipn. lia. Qed.

Theorem main_model_rt_capped : forall {St ptr : Type} (io : IOStyle St) (drv_malloc : Z -> M St (option ptr))
  (drv_free : ptr -> M St unit) (read_stage : Z) (alloc_init : Z -> M St unit) (run : Z -> list Z -> M St Z)
  (alloc_count : M St Z) (max_input : Z),
  (exists k, max_input = 2 ^ k /\ 16 <= k) -> forall argv,
  main_model_rt io drv_malloc drv_free read_stage alloc_init run alloc_count max_input argv
  = main_model_rt io drv_malloc drv_free read_stage alloc_init (run_capped max_input run) alloc_count max_input argv.
Proof.
  intros St ptr io drv_malloc drv_free read_stage alloc_init run alloc_count max_input HM argv.
  unfold main_model_rt. destruct (negb _); [reflexivity|].
  apply (Mall_bind_ext (rd_capQ max_input)); [eapply read_all_rt_cap; exact HM|].
  intros [|buf content] H; [reflexivity|]. cbn [rd_capQ] in H. cbv zeta.
  destruct (zlength content <? HDR_MIN); [reflexivity|].
  destruct (zlength content <? HDR_MIN + Z.land (le16 content) 32767); [reflexivity|].
  unfold run_capped.
  rewrite (proj2 (Z.ltb_lt _ _) (Z.le_lt_trans _ _ _ (zlength_skipn_le _ content) H)).
  reflexivity.
Qed.

(** the round-trip pin *)
Corollary main_model_rt_capped_rt : forall {St ptr : Type} (io : IOStyle St) (drv_malloc : Z -> M St (option ptr))
  (drv_free : ptr -> M St unit) (read_stage : Z) (alloc_init : Z -> M St unit) (run : Z -> list Z -> M St Z)
  (alloc_count : M St Z) argv,
  main_model_rt io drv_malloc drv_free read_stage alloc_init run alloc_count MAX_INPUT_RT argv
  = main_model_rt io drv_malloc drv_free read_stage alloc_init (run_capped MAX_INPUT_RT run) alloc_count MAX_INPUT_RT argv.
Proof. intros. apply main_model_rt_capped. exists 26. split; [reflexivity| lia]. Qed.

(** ** 5. The round-trip pin under Spec/Driver's OWN names. A file that Requires Import this one AFTER
    Spec.Driver reads MAX_INPUT / READ_FUEL / read_loop_body / read_all / main_model as the round-trip's (2^29):
    the carried compress main walk (the W5P/P/Drv_main files) and W5P/P/Driver_iface.rmain_stmt then state and prove the
    round-trip binary's driver with no other text change. The bodies are Spec/Driver's, line for line; only
    MAX_INPUT's value differs. [main_model_pin]: the pinned model IS main_model_rt at MAX_INPUT_RT (by conversion). *)
Definition MAX_INPUT : Z := 67108864.

Lemma MAX_INPUT_pin : MAX_INPUT = MAX_INPUT_RT.
Proof. reflexivity. Qed.

(** the read buffer cli.c reads into (the model's read_stage): the round-trip image's static read_stage, 64 KiB at
            (main's auipc a0,0x16 / addi s6,a0,-1779 at        ). Lib/Stage's pstage is gzio's (       ), shared by the
    other worlds; this name shadows it in the files that import this one last. *)
Definition pstage : Z := (symaddr Symbols.Plain.s_read_stage).

Section DriverPin.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> M St unit.
Variable run : Z -> list Z -> M St Z.
Variable alloc_count : M St Z.

Definition read_loop_body (fd : Z) (path : list Z) (st : @rd_st ptr) : M St (@rd_st ptr + @rd_result ptr) :=
  let len := zlength (rd_content st) in

  g <- (if len =? rd_cap st then
          if MAX_INPUT <=? rd_cap st then
            io_diag io DTooBig ;;; mret None
          else
            nb <- drv_malloc (rd_cap st * 2) ;;
            match nb with
            | None => io_diag io DOom ;;; mret None
            | Some nb' => drv_free (rd_buf st) ;;;
                          mret (Some (mkRd nb' (rd_cap st * 2) (rd_content st)))
            end
        else mret (Some st)) ;;
  match g with
  | None => mret (inr RdExit)
  | Some st1 =>
      s <- mget ;;
      let buf := read_stage in
      let cnt := Z.min (rd_cap st1 - len) 65536 in
      a <- msys (NRead fd buf cnt) (dec_read buf cnt) ;;
      match a with
      | RdErr _ => io_diag io (DReadError path) ;;; mret (inr RdExit)
      | RdData bs =>
          if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
          else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
      end
  end.

Definition READ_FUEL : nat := Z.to_nat (MAX_INPUT + 16).

Definition read_all (path : list Z) : M St (@rd_result ptr) :=
  r <- msys (NOpenR (map (Z_to_bv 8) path)) dec_open ;;
  match r with
  | SErr _ => io_diag io (DCannotOpen path) ;;; mret RdExit
  | SVal fd =>
      b <- drv_malloc 65536 ;;
      match b with
      | None => io_diag io DOom ;;; mret RdExit
      | Some buf =>
          res <- mloop READ_FUEL (read_loop_body fd path) (mkRd buf 65536 []) ;;
          match res with
          | RdExit => mret RdExit
          | RdDone buf' content => _ <- msys (NClose fd) dec_close ;; mret (RdDone buf' content)
          end
      end
  end.

Definition main_model (argv : list (list Z)) : M St Z :=
  if negb (Z.of_nat (length argv) =? 2) then
    io_diag io (DUsage (nth 0 argv [])) ;;; mret 2
  else
    ra <- read_all (nth 1 argv []) ;;
    match ra with
    | RdExit => mret 2
    | RdDone buf content =>
        let len := zlength content in
        if len <? HDR_MIN then io_diag io DShortHdr ;;; drv_free buf ;;; mret 2
        else
          let cfg_word := le16 content in
          let count_allocs := Z.testbit cfg_word 15 in
          let config_len := Z.land cfg_word 0x7fff in
          if len <? HDR_MIN + config_len then io_diag io DCfgOverrun ;;; drv_free buf ;;; mret 2
          else
            let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
            let payload := skipn (Z.to_nat (6 + config_len)) content in
            let cfg := if 0 <? config_len then znth content 2 else 0 in
            alloc_init bitmap ;;;
            status <- run cfg payload ;;
            status' <- (if count_allocs then
                          n <- alloc_count ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                        else mret status) ;;
            drv_free buf ;;;
            mret status'
    end.

(* step by step, so that the conversion never unfolds READ_FUEL's 2^29-sized nat *)
Lemma read_loop_body_pin :
  read_loop_body = read_loop_body_rt io drv_malloc drv_free read_stage MAX_INPUT_RT.
Proof. reflexivity. Qed.

Lemma READ_FUEL_pin : READ_FUEL = READ_FUEL_rt MAX_INPUT_RT.
Proof. unfold READ_FUEL, READ_FUEL_rt. rewrite MAX_INPUT_pin. reflexivity. Qed.

Lemma read_all_pin : read_all = read_all_rt io drv_malloc drv_free read_stage MAX_INPUT_RT.
Proof.
  unfold read_all, read_all_rt. rewrite read_loop_body_pin, READ_FUEL_pin. reflexivity.
Qed.

Lemma main_model_pin : forall argv,
  main_model argv = main_model_rt io drv_malloc drv_free read_stage alloc_init run alloc_count MAX_INPUT_RT argv.
Proof. intros argv. unfold main_model, main_model_rt. rewrite read_all_pin. reflexivity. Qed.
End DriverPin.

(** the pinned model runs [run] only on a payload below 2^29 *)
Corollary main_model_capped_pin : forall {St ptr : Type} (io : IOStyle St) (drv_malloc : Z -> M St (option ptr))
  (drv_free : ptr -> M St unit) (read_stage : Z) (alloc_init : Z -> M St unit) (run : Z -> list Z -> M St Z)
  (alloc_count : M St Z) argv,
  main_model io drv_malloc drv_free read_stage alloc_init run alloc_count argv
  = main_model io drv_malloc drv_free read_stage alloc_init (run_capped MAX_INPUT_RT run) alloc_count argv.
Proof.
  intros. rewrite !main_model_pin. apply main_model_rt_capped_rt.
Qed.

(** ** 6. The round-trip's too-big message under Spec's OWN names. cli.c prints MAX_INPUT with the same format
    ("cli: input >= %u bytes, refused\n": the round-trip image's        , read           , as compress's), so the round
    trip's message reads "536870912" (main's lui a2,0x4000 at        , the 64 MiB pin) where Spec/Stdio's pieces_too_big reads
    "67108864". [pieces_too_big] / [s_diag] / [io_S] / [io] are Spec/Stdio's, Spec/Driver's and Spec/Prog's texts with
    that one string changed; a file importing this one last reads them as the round-trip's. *)
Definition pieces_too_big : list (list Z) :=
  [ str "cli: input >= "; []; []; str "67108864"; str " bytes, refused" ++ [10] ].

Section IO_S.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Definition s_diag (d : diag_msg) : M St unit :=
  match d with
  | DUsage argv0 => stderr_fprintf (pieces_usage argv0)
  | DCannotOpen p => stderr_fprintf (pieces_cannot_open p)
  | DReadError p => stderr_fprintf (pieces_read_error p)
  | DOom => stderr_fwrite (concat pieces_oom)
  | DTooBig => stderr_fprintf pieces_too_big
  | DShortHdr => stderr_fwrite (concat pieces_short_hdr)
  | DCfgOverrun => stderr_fwrite (concat pieces_cfg_overrun)
  end.
Definition io_S : IOStyle St := mkIO St s_diag (stdout_exit_flush get_so set_so).
End IO_S.

Definition io : IOStyle Prog.PState := io_S Prog.ps_so Prog.set_so_ps.

(** every message but the too-big one is Spec's *)
Lemma s_diag_spec : forall {St : Type} d, d <> DTooBig -> s_diag (St:=St) d = Driver.s_diag (St:=St) d.
Proof.
  (* never try conversion on the DTooBig branch: the two messages differ, and the failing check unfolds stderr_fprintf
     (drv7: Driver_rt timed out at 1500 s on `destruct d; try reflexivity`) *)
  intros St d H. destruct d; [reflexivity | reflexivity | reflexivity | reflexivity | exfalso; apply H; reflexivity
                             | reflexivity | reflexivity].
Qed.
