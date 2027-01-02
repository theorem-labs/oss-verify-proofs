(** * Common.SymExec — a REFLECTIVE certified symbolic executor (prototype).

    EXPLORATION / PROTOTYPE.  This file is an alternative to the per-instruction
    tactic route of [PropExec]/[StepTac]: instead of one [eapply step_* ; ...]
    block per instruction, a straight line of instructions is discharged by a
    single application of one soundness theorem whose hypothesis is a
    [vm_compute]d equation over DEEP SYNTAX.

    The three pieces:

    - [expr] — a deep-embedded symbolic value language.  Its constructors mirror
      the ISA's own value primitives ([Sem.alu64], [Sem.alu32], [Sem.mul_div]),
      which is what makes the soundness proof one line per instruction: the
      generic step lemmas [PropExec.step_opimm_gen] & co. are already stated in
      exactly those terms.  Literals are plain [Z] (never [bv]) so that nothing
      [vm_compute] ever touches contains a bitvector — see the OOM trap below.
    - [sym_state] — a literal [Z] pc, a list of [expr] for the 32 registers,
      and a SYMBOLIC MEMORY: a store log over an opaque base memory.  Its
      DENOTATION [st_ok] into a real [machine_state] takes the log to a fold
      of [CatExec.wbytes] — the same layering the tactic route builds by hand.
    - [sym_exec] — a computable fixpoint that fetches, decodes and steps from
      the current symbolic pc, accumulating side conditions, and stops
      cleanly at anything it does not model.  [sym_exec_sound] turns a
      successful run into [CatSim.msteps].

    THE MEMORY MODEL, in one paragraph.  An address is kept in the normal
    form [saddr] = "symbolic base + literal offset", where a base is either
    the literal 0 ([SBLit] — globals, [.data], image constants) or an
    ambient symbolic value ([SBVar n] — the ASLR [sp], a heap pointer, an
    argv-derived pointer).  A load walks the log ([sm_lookup]): with the
    SAME base the offsets decide hit / free-skip / stuck by [Z] arithmetic
    that [vm_compute] settles; with DIFFERENT bases it emits an
    [SCDisjoint] obligation and carries on, so cross-base reasoning is
    first class rather than assumed away.  A load that falls through the
    whole log emits [SCReadBase], the hook for the per-image [rdn] facts a
    proof already has, and its result is a fresh [EVar].  A store emits
    [SCStoreOk] stated against the ORIGINAL memory — [mem_denot_grows] and
    [StoreOk.store_ok_mono] lift it through the chain — so a store site
    never peels an overlay.  [Common/Footprint] is where a binary states
    its layout once and discharges the [SCFlat]/[SCDisjoint] batch.

    TRAP AVOIDANCE.  Everything [sym_exec] computes over is closed: [Z]
    literals, register indices, and the (closed) memory image.  Symbolic
    quantities — the ASLR stack pointer, argc, input bytes — appear only as
    [EVar n], interpreted by a valuation [env : nat -> word] that
    [vm_compute] never sees.  In particular a [vm_compute]d
    [sym_exec segs fuel dirs ss0 []] contains no [bv] variable.

    WHAT IS *NOT* HERE.  Loads [lb] and [lh]
    and stores [sh]/[sw] (no value-precise step lemma exists for them);
    a log hit at anything other than an exact 8-byte slot (a narrow
    reload of a wider slot needs byte-extraction [expr]s); a data-
    dependent offset (a bump allocator advancing by a symbolic length);
    a read spanning several log entries (a buffer filled by a loop);
    [ecall] and compressed encodings.  In every one of those cases
    [sym_step] returns [None], which makes [sym_exec] stop at that
    instruction and hand the state back to the existing tactic layer.
    Nothing is admitted. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import
  PropExec CatExec CatSim SeqExec StoreOk Footprint.
Import ListNotations.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SymExec () := KReplay.lz_vm "#%,UC99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only7SymExec7WithFP13envI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!v2~!v2&9sym_state00I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine!smC5!s]$5Instr5instr00!uz<4list!ux~!ux,8sidecond!t<~!t<,4exp!un55Logic2eq00C!wKY:fetch_wordC!{I@7Z_to_bv!|~~!|~'4s_pcK!{LC1!xr=bool!v0\8is_ecallK!t-A2!tN=prod!wr/!~n4Z!tl=!{T%7DecodeC:d!s-$_anyK!t=A1!#4,=Z02!w}~!w}'8!~q%ep!t:~!t:'9scs_denot!t;~!t;'5st_ok!}1:x!x9DPrelude5bvmap!#80F1!t983and00C8!uet8PropExec4mks!vn~!vn+9mem!x'~!x'3_log!t7~!t7'7regs_ok!t9~!t9'6s_regs!~2~!~2+log_flat!#=zY>!#=z&result!#7;[4stepK!tRi1C!|m78eq_ind_rK!#?mL!sp97f_equal!#;p~!#;p'setK!#?d~!#?d-1C56Stdlib6ZArith6BinInt1Z6shiftl!#?$@9bv_signed!sn<3addK!#Ca@1K!#F[~!#F[31!#8'H6bv_eqbK!#JDC!#==@1K!yg74Tru!tX$!t'?4BvWf!#4&~!#4&'r_upd!{C~!{C+ridx!#6L~!#6L+next!~&86!~t%K!#>::1!#<~~6regupd!t1~c5v_lui!u;~c6v_addiK!#@a;!va~ec8step!uY$3!|K%7tactics<!#7K%_help!xM:q01!z=~!z=':!v?%_li!#AE~!#AE&;!#@4%_upd!#;0M2!wk~c7v_auipc!t2~c:!xw$!t5%!~G;sym!wH~!wH+!ud&!x_~!x_/6edenot!xZN3!#K&~4btgt!t/v7SeqExec=!xV$jal_lin!#HZ~!#HZ&8btgt_li!w$O4!#=>~!#=>,get!#BI;4lan!#[9Bbv_wr!#Qj>1Z03!#ZGC2!x]~6v_jalr!zp~c4getr!u9~9!zp'!u<~ec9jalr_tgtZ!z:~!z:'<!t;'_lit!#^e;3nat00!#L+~!#L+/2!#YL75False!#e/9!#HG$0!#9#79!s_$_ind!#i-Galuop!ud~!ud33!t8~!t814!uvHmul!uv~!uv55!t8~!t816!uvG;branch_!#mF$!#8yM5!v|Isize!s~P6!#;a~!#;a&to_saddr!#p-~!#p-%5!t7$00!uM~!uM'9sm_looku!#i_~!#i_&6a_base!t8~!t8'5a_of!#V@~!#V@&;!zl$_bytes!#[3A2!}|~!}|'!#wn+2K!#:I?!sEB1!tz~!tz55!}v~!}v+mkSext32!#;G+7Classes9MorphismsNtrans_sym_co_inv_impl_m!sF&!sa5?Relation!s6'Equivalence_PER!sXE>eq_e!s[,!tl?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!uhE<eq_R!sU=!t4,?eq!u_&!t`&!#4P~!#4P&!#r%~!#r%->!#9F&!#sC$!#9L~!#9L'base!#@E~!#@E'!#:_%1K!#>-L!sRO2!sRN3!sRN4!$%\A1C:!#4V~!#4V$WithSegs>!#~T'_con!#uv~!#uv'sc!#zh%!u]~!u]3?!#?g'_soun!#gG~c3rdn!#wZY@word_to_l!#>'%!#az~7!#fg$d!#TW}?!u;$_le_to_Z_8!v5K6BvBase=!se0!#Yp@;bv_un!#v'%!#dD~rdn_lengthC!}~;6!sF&!|[~!|[&7sc_fla!#9A~!#9A&!x:2!#nB~!#nB&bu!xbAC!$;g%_!xj~!xj/!te&hu!#^{~4v_lw!yQ~!yQ,!uC$!t9~!t9+>!#G<&!#8G%!wi~!wi&wu!#U/M7!#AM~!#AM%6sentry!#AN~!#AN'!t:'!#Mu~!#Mu44!$D'Zstore_ok!#9~wtoreOk=!t2'_mono!#6'~!#6'&!$<^'_grow!#=^v7CatExec6w!#>hz!#=\&!#30$sb!#p#;2l!#Yd~!#Yd&6b!#3D$!tT=!sB=3pow!$6I<of_n!#<2~!#<2';!vh%w_val!ww~!t5&d_val!#5^M8!#^q~!#^q&mkAlu!$80@3Sem5alu64!$8XH4sex!#9K~c>!vn$opimm_gen!#VL>M!#Zz$co_eq!#ZyV=eq_Tran!$K^$!#\4?!#X+'_partial_app!t9N8symmetry!#YCHS!sT%ic!y<~!y<':sext64!$1W~!$1W-!zR$_!$'{R9!z\Jz!z\~ExecA!~L%hift!z_'!wh~!wh'z!wh+!vQN:!u~~!#5L%op_gen!tbN;!sRH!#z'$1!#4gH32!sNFlow3!$82~c@!#4d+32!y,~!y,/<s!#I^$!uS$!wKN<!v#~cC!|/0!v&~!v&2z!v&Y=!v&~!$7S%op!u|%!tdN>!sRN?!sRN@!sRNA!sRNB!}9E7mul_div!w6~c<!w6$mul!w5RC!#@^~!#@^$mul!xt%!$%fF6awidth!$%gOD!sRNE!$21Hmoop!tRPF!s~Hcsr!s~RG!sRNH!tRG4ffmt!tQPI!sRNJ!u}Hfma!u}RK!yRHfari!t#RL!sRNM!tSIsgn!tSRN!t#G9fminmax!t&RO!u'Icmp!t#RP!t#G7fcvt_ty!t$PQ!u%Imvdir!t#PR!sRNS".
Open Scope bv_scope.

Section WithFP1.
Context {fx : FPState}.

(* ######################################################################### *)
(* 1. The symbolic value language                                            *)
(* ######################################################################### *)

(** A symbolic 64-bit value.  [ELit z] denotes [Z_to_bv 64 z] (so the
    literal is an ordinary [Z] and folding is [Z] arithmetic — no [bv]
    ever enters a [vm_compute]d term).  [EVar n] denotes [E n] for the
    ambient valuation; this is how the quantified initial [sp], [argc]
    and any input-dependent value get in.

    The remaining four constructors are the ISA's own value primitives,
    so that [edenot] of a symbolic register is SYNTACTICALLY the value
    the generic [step_*_gen] lemmas write back. *)
Inductive expr : Type :=
| ELit  (z : Z)
| EVar  (n : nat)
| EAlu  (op : aluop) (a b : expr)   (** [alu64 op a b] *)
| EAluw (op : aluop) (a b : expr)   (** [sext 64 (alu32 op (low32 a) (low32 b))] *)
| EMd   (op : mulop) (a b : expr)   (** [mul_div op a b] *)
| EMdw  (op : mulop) (a b : expr).  (** [sext 64 (mul_div op (low32 a) (low32 b))] *)

Definition env := nat -> word.

Fixpoint edenot (E : env) (e : expr) : word :=
  match e with
  | ELit z => Z_to_bv 64 z
  | EVar n => E n
  | EAlu op a b => alu64 op (edenot E a) (edenot E b)
  | EAluw op a b => sext 64 (alu32 op (low32 (edenot E a)) (low32 (edenot E b)))
  | EMd op a b => mul_div op (edenot E a) (edenot E b)
  | EMdw op a b => sext 64 (mul_div op (low32 (edenot E a)) (low32 (edenot E b)))
  end.

(* ------------------------------------------------------------------ *)
(* Z-level plumbing for literals                                       *)
(* ------------------------------------------------------------------ *)

Lemma Z_to_bv64_wrap_l : forall a b, Z_to_bv 64 (bv_wrap 64 a + b) = Z_to_bv 64 (a + b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zplus_mod_idemp_l.
Qed.

Lemma Z_to_bv64_wrap_r : forall a b, Z_to_bv 64 (a + bv_wrap 64 b) = Z_to_bv 64 (a + b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zplus_mod_idemp_r.
Qed.

Lemma Z_to_bv64_wrap_sub : forall a b,
  Z_to_bv 64 (bv_wrap 64 a - bv_wrap 64 b) = Z_to_bv 64 (a - b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. reflexivity.
Qed.

(** The pc of a symbolic state is a [Z]; every straight-line instruction
    advances it by 4 through [v_addi].  This is the only lemma that keeps
    the pc a literal. *)
Lemma v_addi_lit : forall p i, v_addi (Z_to_bv 64 p) i = Z_to_bv 64 (p + i).
Proof. intros p i. unfold v_addi. rewrite Z_to_bv_unsigned. apply Z_to_bv64_wrap_l. Qed.

Lemma btgt_lit : forall p i, btgt (Z_to_bv 64 p) i = Z_to_bv 64 (p + i).
Proof. intros. apply v_addi_lit. Qed.

Lemma v_auipc_lit : forall p i, v_auipc (Z_to_bv 64 p) i = Z_to_bv 64 (i + p).
Proof.
  intros p i. unfold v_auipc. rewrite Z_to_bv_unsigned. apply Z_to_bv64_wrap_r.
Qed.

Lemma jalr_tgt_lit : forall z i,
  jalr_tgt (Z_to_bv 64 z) i = Z_to_bv 64 (Z.land (bv_wrap 64 z + i) (-2)).
Proof. intros z i. unfold jalr_tgt, jalr_tgtZ. rewrite Z_to_bv_unsigned. reflexivity. Qed.

(** [sext]/[zext] on a literal.  Both are definitionally [Z_to_bv] of the
    signed/unsigned value, which is what lets the immediates of the decoded
    AST become [ELit]s. *)
Lemma sext64_lit : forall {n} (b : bv n), sext 64 b = Z_to_bv 64 (bv_signed b).
Proof. reflexivity. Qed.

Lemma zext64_lit : forall {n} (b : bv n), zext 64 b = Z_to_bv 64 (bv_unsigned b).
Proof. reflexivity. Qed.

Lemma bv_wrap_32_64 : forall z, bv_wrap 32 (bv_wrap 64 z) = bv_wrap 32 z.
Proof.
  intro z. rewrite bv_wrap32_mod, !bv_wrap64_mod, bv_wrap32_mod.
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity | lia | lia |].
  exists (2^32)%Z. reflexivity.
Qed.

Lemma low32_lit : forall z, low32 (Z_to_bv 64 z) = Z_to_bv 32 z.
Proof.
  intro z. unfold low32. apply bv_eq.
  rewrite bv_extract_unsigned, Z.shiftr_0_r, !Z_to_bv_unsigned.
  apply bv_wrap_32_64.
Qed.

Lemma sext32_low32 : forall {n} (b : bv n), sext 32 b = low32 (Z_to_bv 64 (bv_signed b)).
Proof. intros n b. rewrite low32_lit. reflexivity. Qed.

Lemma zext32_low32 : forall {n} (b : bv n), zext 32 b = low32 (Z_to_bv 64 (bv_unsigned b)).
Proof. intros n b. rewrite low32_lit. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Smart constructors: constant folding                                *)
(* ------------------------------------------------------------------ *)

(** Folding [ALU_ADD]/[ALU_SUB] on literals is what keeps a real compiled
    prologue's [li]/[mv]/[addi] chain collapsed to one [ELit] per register
    instead of a growing tree.  The nested cases
    ([(base + x) + y ~> base + (x+y)]) are what keeps a SYMBOLIC base —
    [sp] after two [addi sp,sp,-16]s, or a heap pointer that has been
    bumped twice — in the [EVar n + literal] normal form that [to_saddr]
    below recognises as an address.  (The other eight [aluop]s and the
    [mulop]s fold the same way; each costs one more three-line lemma of
    the shape below.) *)
Definition mkAlu (op : aluop) (a b : expr) : expr :=
  match op with
  | ALU_ADD =>
      match b with
      | ELit y =>
          match a with
          | ELit x => ELit (x + y)
          | EAlu ALU_ADD a' (ELit x) => EAlu ALU_ADD a' (ELit (x + y))
          | _ => EAlu ALU_ADD a b
          end
      | _ => EAlu ALU_ADD a b
      end
  | ALU_SUB =>
      match b with
      | ELit y =>
          match a with
          | ELit x => ELit (x - y)
          | EAlu ALU_ADD a' (ELit x) => EAlu ALU_ADD a' (ELit (x - y))
          | _ => EAlu ALU_SUB a b
          end
      | _ => EAlu ALU_SUB a b
      end
  | _ => EAlu op a b
  end.

Lemma alu64_add_lit : forall x y,
  alu64 ALU_ADD (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x + y).
Proof.
  intros x y. rewrite alu_add. unfold v_add. rewrite !Z_to_bv_unsigned.
  rewrite Z_to_bv64_wrap_l, Z_to_bv64_wrap_r. reflexivity.
Qed.

Lemma alu64_sub_lit : forall x y,
  alu64 ALU_SUB (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x - y).
Proof.
  intros x y. rewrite alu_sub. unfold v_sub. rewrite !Z_to_bv_unsigned.
  apply Z_to_bv64_wrap_sub.
Qed.

(** [(u + x) + y = u + (x+y)] on the ALU, with [x],[y] literals. *)
Lemma Z_to_bv64_wrap_sub_l : forall a b,
  Z_to_bv 64 (bv_wrap 64 a - b) = Z_to_bv 64 (a - b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zminus_mod_idemp_l.
Qed.

Lemma Z_to_bv64_wrap_sub_r : forall a b,
  Z_to_bv 64 (a - bv_wrap 64 b) = Z_to_bv 64 (a - b).
Proof.
  intros a b. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zminus_mod_idemp_r.
Qed.

(** The two "register plus literal" normal forms, as [Z] arithmetic on
    [bv_unsigned].  Everything below rewrites through these. *)
Lemma v_add_lit : forall (u : word) x,
  v_add u (Z_to_bv 64 x) = Z_to_bv 64 (bv_unsigned u + x).
Proof.
  intros u x. unfold v_add. rewrite Z_to_bv_unsigned. apply Z_to_bv64_wrap_r.
Qed.

Lemma v_add_comm : forall x y : word, v_add x y = v_add y x.
Proof. intros x y. unfold v_add. f_equal. lia. Qed.

Lemma v_sub_lit : forall (u : word) x,
  v_sub u (Z_to_bv 64 x) = Z_to_bv 64 (bv_unsigned u - x).
Proof.
  intros u x. unfold v_sub. rewrite Z_to_bv_unsigned.
  apply Z_to_bv64_wrap_sub_r.
Qed.

Lemma alu64_add_add_lit : forall (u : word) x y,
  alu64 ALU_ADD (alu64 ALU_ADD u (Z_to_bv 64 x)) (Z_to_bv 64 y)
  = alu64 ALU_ADD u (Z_to_bv 64 (x + y)).
Proof.
  intros u x y. rewrite !alu_add, !v_add_lit, Z_to_bv_unsigned,
    Z_to_bv64_wrap_l. f_equal. lia.
Qed.

Lemma alu64_add_sub_lit : forall (u : word) x y,
  alu64 ALU_SUB (alu64 ALU_ADD u (Z_to_bv 64 x)) (Z_to_bv 64 y)
  = alu64 ALU_ADD u (Z_to_bv 64 (x - y)).
Proof.
  intros u x y. rewrite alu_sub, !alu_add, !v_add_lit, !v_sub_lit,
    !Z_to_bv_unsigned, !Z_to_bv64_wrap_sub_l. f_equal. lia.
Qed.

Lemma mkAlu_denot : forall E op a b,
  edenot E (mkAlu op a b) = alu64 op (edenot E a) (edenot E b).
Proof.
  intros E op a b. destruct op; try reflexivity;
    (destruct b as [y| | | | | ]; [|reflexivity..]);
    (destruct a as [x| |op' a1 a2| | | ]; [| |  |reflexivity..]);
    try reflexivity;
    try (cbn [edenot]; auto using alu64_add_lit, alu64_sub_lit; fail);
    destruct op'; try reflexivity;
    (destruct a2 as [z| | | | | ]; [|reflexivity..]);
    cbn [edenot]; auto using alu64_add_add_lit, alu64_add_sub_lit.
Qed.

(* ######################################################################### *)
(* 2. The symbolic register file and state                                   *)
(* ######################################################################### *)

Definition ridx (r : reg) : nat := Z.to_nat (bv_unsigned r).

Lemma ridx_inj : forall r r' : reg, ridx r = ridx r' -> r = r'.
Proof.
  intros r r' H. apply bv_eq. unfold ridx in H.
  pose proof (u5_range r). pose proof (u5_range r').
  lia.
Qed.

(** Register 0 is not stored: [sr_get] answers [ELit 0] for it, matching
    [getr]'s hard-wired x0. *)
Definition sr_get (sr : list expr) (r : reg) : expr :=
  if bv_eqb r 0 then ELit 0 else nth (ridx r) sr (ELit 0).

(** A total update: extends the list with [ELit 0] padding rather than
    carrying a [length sr = 32] invariant. *)
Fixpoint sr_upd (sr : list expr) (n : nat) (e : expr) : list expr :=
  match n with
  | O => match sr with [] => [e] | _ :: t => e :: t end
  | S n' => match sr with
            | [] => ELit 0 :: sr_upd [] n' e
            | h :: t => h :: sr_upd t n' e
            end
  end.

Lemma nth_sr_upd : forall n sr e i,
  nth i (sr_upd sr n e) (ELit 0) =
    if Nat.eqb i n then e else nth i sr (ELit 0).
Proof.
  induction n as [|n IH]; intros sr e i.
  - destruct sr; destruct i; cbn; try reflexivity;
      destruct i; reflexivity.
  - destruct sr as [|h t]; destruct i as [|i]; cbn; try reflexivity.
    + rewrite IH. destruct (Nat.eqb i n); [reflexivity|].
      destruct i; reflexivity.
    + apply IH.
Qed.

(* ######################################################################### *)
(* 2b. Symbolic addresses and the store log                                  *)
(* ######################################################################### *)

(** An address is kept in the NORMAL FORM "symbolic base + literal
    offset".  A base is either the literal 0 ([SBLit] — absolute
    addresses: globals, .data, an image constant) or one of the ambient
    symbolic values ([SBVar n] — the ASLR [sp], a heap pointer returned
    by mmap/brk, an argv-derived pointer).  Nothing else: this is what
    makes the load resolver's offset arithmetic plain [Z] arithmetic,
    which [vm_compute] decides.

    Cross-base reasoning is FIRST CLASS: two different bases are never
    assumed disjoint, they emit an [SCDisjoint] obligation. *)
Inductive sbase : Type :=
| SBLit
| SBVar (n : nat).

Definition sbase_eqb (b1 b2 : sbase) : bool :=
  match b1, b2 with
  | SBLit, SBLit => true
  | SBVar n, SBVar m => Nat.eqb n m
  | _, _ => false
  end.

Lemma sbase_eqb_eq : forall b1 b2, sbase_eqb b1 b2 = true -> b1 = b2.
Proof.
  intros [|n] [|m] H; try discriminate; [reflexivity|].
  cbn in H. apply Nat.eqb_eq in H. subst. reflexivity.
Qed.

Record saddr : Type := SA { a_base : sbase; a_off : Z }.

(** A store log entry: address, width in bytes, stored value. *)
Record sentry : Type := SE { e_addr : saddr; e_width : nat; e_val : expr }.

Definition bdenot (E : env) (b : sbase) : word :=
  match b with SBLit => Z_to_bv 64 0 | SBVar n => E n end.

(** Written with [v_addi] — exactly the shape the machine's addressing
    mode produces — so that the address side of every load/store lemma
    matches by [rewrite], not by [bv] normalisation. *)
Definition adenot (E : env) (a : saddr) : word :=
  v_addi (bdenot E (a_base a)) (a_off a).

(** Recognise "[expr] used as a base register, plus a displacement" as a
    symbolic address.  Anything else stops the executor. *)
Definition to_saddr (e : expr) (i : Z) : option saddr :=
  match e with
  | ELit z => Some (SA SBLit (z + i))
  | EVar n => Some (SA (SBVar n) i)
  | EAlu ALU_ADD (EVar n) (ELit z) => Some (SA (SBVar n) (z + i))
  | EAlu ALU_ADD (ELit z) (EVar n) => Some (SA (SBVar n) (z + i))
  | _ => None
  end.

Lemma u_Z_to_bv64_0 : bv_unsigned (Z_to_bv 64 0) = 0%Z.
Proof. rewrite Z_to_bv_unsigned. reflexivity. Qed.

Lemma to_saddr_denot : forall E e i a,
  to_saddr e i = Some a -> adenot E a = v_addi (edenot E e) i.
Proof.
  intros E e i a H. unfold adenot.
  destruct e as [z|n|op e1 e2| | | ]; cbn in H;
    try discriminate.
  - injection H as <-. cbn [a_base a_off bdenot edenot].
    unfold v_addi. rewrite u_Z_to_bv64_0, Z_to_bv_unsigned,
      Z_to_bv64_wrap_l. f_equal; lia.
  - injection H as <-. reflexivity.
  - destruct op; cbn in H; try discriminate.
    destruct e1; destruct e2; cbn in H; try discriminate;
      injection H as <-; cbn [a_base a_off bdenot edenot]; rewrite alu_add.
    + (* [ELit z + EVar n]: commute the literal to the right first *)
      rewrite v_add_comm, v_add_lit. unfold v_addi.
      rewrite Z_to_bv_unsigned, Z_to_bv64_wrap_l. f_equal; lia.
    + (* [EVar n + ELit z] *)
      rewrite v_add_lit. unfold v_addi.
      rewrite Z_to_bv_unsigned, Z_to_bv64_wrap_l. f_equal; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The state                                                           *)
(* ------------------------------------------------------------------ *)

(** [s_log] is the store log, MOST RECENT FIRST; [s_next] is the next
    free valuation index (fresh symbolic values for bytes read out of
    the base memory are [EVar] at these indices, starting at 32 —
    indices below 32 are the entry register values, see [sr_id]). *)
Record sym_state : Type := SS {
  s_pc   : Z;
  s_regs : list expr;
  s_log  : list sentry;
  s_next : nat
}.

(** Write [e] to [rd] (x0 discarded) and set the pc. *)
Definition sset (ss : sym_state) (rd : reg) (e : expr) (npc : Z) : sym_state :=
  SS npc (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) e)
     (s_log ss) (s_next ss).

Definition sjump (ss : sym_state) (npc : Z) : sym_state :=
  SS npc (s_regs ss) (s_log ss) (s_next ss).

(* ------------------------------------------------------------------ *)
(* Denotation into the concrete machine state                          *)
(* ------------------------------------------------------------------ *)

Definition regs_ok (E : env) (sr : list expr) (regs : bvmap 5 word) : Prop :=
  forall r : reg, getr regs r = edenot E (sr_get sr r).

(** The log denotes a fold of [wbytes] over the base memory: the oldest
    entry is applied first, so the head of the list is the outermost —
    exactly the layering the tactic route builds by hand. *)
Fixpoint mem_denot (E : env) (base : word -> option byte)
                   (log : list sentry) : word -> option byte :=
  match log with
  | [] => base
  | SE a w v :: rest =>
      wbytes (mem_denot E base rest) (adenot E a)
             (word_to_le_bytes w (edenot E v))
  end.

(** Everything the log does to memory only ADDS defined bytes, which is
    what lets a [store_ok] obligation be stated against the ORIGINAL
    memory and lifted through the whole chain (see [SCStoreOk]). *)
Lemma mem_denot_grows : forall E base log, mem_grows base (mem_denot E base log).
Proof.
  intros E base log. induction log as [|[a w v] rest IH]; cbn [mem_denot].
  - apply mem_grows_refl.
  - eapply mem_grows_trans; [exact IH | apply wbytes_grows].
Qed.

(** Every logged store address is flat (no wraparound).  Established one
    entry at a time from the [SCFlat] the store emits; consumed by every
    later load, which is why a same-base overlap test costs no side
    condition at all. *)
Fixpoint log_flat (E : env) (log : list sentry) : Prop :=
  match log with
  | [] => True
  | SE a w _ :: rest =>
      (0 <= bv_unsigned (bdenot E (a_base a)) + a_off a)%Z
      /\ (bv_unsigned (bdenot E (a_base a)) + a_off a < 2^64)%Z
      /\ (bv_unsigned (bdenot E (a_base a)) + a_off a + Z.of_nat w <= 2^64)%Z
      /\ log_flat E rest
  end.

(** [ms] is described by [ss] under valuation [E]: same registers, same
    pc, and a memory that is the base memory with the log's writes
    layered on top. *)
Definition st_ok (E : env) (base rom : word -> option byte)
                 (ss : sym_state) (ms : machine_state) : Prop :=
  exists regs, ms = mkst regs (Z_to_bv 64 (s_pc ss))
                          (mem_denot E base (s_log ss)) rom
            /\ regs_ok E (s_regs ss) regs
            /\ log_flat E (s_log ss).

Lemma regs_ok_upd : forall E sr regs rd v e,
  regs_ok E sr regs ->
  edenot E e = v ->
  regs_ok E (if bv_eqb rd 0 then sr else sr_upd sr (ridx rd) e)
            (if bv_eqb rd 0 then regs else regupd regs rd v).
Proof.
  intros E sr regs rd v e Hr Hv.
  destruct (bv_eqb rd 0) eqn:Hrd; [exact Hr|].
  assert (Hne : rd <> 0).
  { intro Hc. subst rd. rewrite bv_eqb_refl in Hrd. discriminate. }
  intro r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r. unfold getr. rewrite Hr0. reflexivity.
  - rewrite nth_sr_upd.
    destruct (Nat.eqb (ridx r) (ridx rd)) eqn:Hi.
    + apply Nat.eqb_eq in Hi. apply ridx_inj in Hi. subst r.
      rewrite getr_same by exact Hne. exact (eq_sym Hv).
    + assert (Hrr : r <> rd).
      { intro Hc. subst r. rewrite Nat.eqb_refl in Hi. discriminate. }
      rewrite getr_other by exact Hrr.
      specialize (Hr r). unfold sr_get in Hr. rewrite Hr0 in Hr. exact Hr.
Qed.

(** Pin one register to a symbolic expression, given that the concrete file
    already agrees.  This is how a block's ENTRY state is built: start from
    [sr_id] (nothing known) and pin the registers the caller has facts for. *)
Lemma regs_ok_pin : forall E sr regs (r : reg) e,
  regs_ok E sr regs ->
  getr regs r = edenot E e ->
  regs_ok E (sr_upd sr (ridx r) e) regs.
Proof.
  intros E sr regs r e Hr Hv r'. unfold sr_get.
  destruct (bv_eqb r' 0) eqn:Hr0.
  - assert (r' = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r'. unfold getr. rewrite Hr0. reflexivity.
  - rewrite nth_sr_upd. destruct (Nat.eqb (ridx r') (ridx r)) eqn:Hi.
    + apply Nat.eqb_eq in Hi. apply ridx_inj in Hi. subst r'. exact Hv.
    + specialize (Hr r'). unfold sr_get in Hr. rewrite Hr0 in Hr. exact Hr.
Qed.

(** The "nothing known" symbolic register file: every register is its own
    variable.  Paired with [E0], [regs_ok_id] gives an [st_ok] for ANY
    concrete state, with no hypotheses at all. *)
Definition sr_id : list expr :=
  [EVar 0; EVar 1; EVar 2; EVar 3; EVar 4; EVar 5; EVar 6; EVar 7;
   EVar 8; EVar 9; EVar 10; EVar 11; EVar 12; EVar 13; EVar 14; EVar 15;
   EVar 16; EVar 17; EVar 18; EVar 19; EVar 20; EVar 21; EVar 22; EVar 23;
   EVar 24; EVar 25; EVar 26; EVar 27; EVar 28; EVar 29; EVar 30; EVar 31].

Definition E0 (regs : bvmap 5 word) : env :=
  fun n => getr regs (Z_to_bv 5 (Z.of_nat n)).

Lemma ridx_range : forall r : reg, (ridx r < 32)%nat.
Proof. intro r. unfold ridx. pose proof (u5_range r). lia. Qed.

Lemma ridx_roundtrip : forall r : reg, Z_to_bv 5 (Z.of_nat (ridx r)) = r.
Proof.
  intro r. apply bv_eq. unfold ridx. rewrite Z_to_bv_unsigned.
  pose proof (u5_range r). rewrite Z2Nat.id by lia.
  apply bv_wrap_bv_unsigned.
Qed.

Lemma regs_ok_id : forall regs, regs_ok (E0 regs) sr_id regs.
Proof.
  intros regs r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r. unfold getr. rewrite Hr0. reflexivity.
  - unfold E0. rewrite <- (ridx_roundtrip r) at 1.
    pose proof (ridx_range r) as Hlt.
    set (n := ridx r) in *. clearbody n.
    cbn [edenot].
    do 32 (destruct n as [|n]; [reflexivity|]).
    exfalso. lia.
Qed.

(** [E0] extended with the values of the bytes the block reads OUT OF the
    base memory, in the order the executor meets them: index [32 + k] is
    the [k]-th such read.  This is the only place the caller has to say
    anything about the contents of memory it did not itself write —
    [argc] at [sp], an image word, a syscall's read buffer. *)
Definition Eplus (regs : bvmap 5 word) (vals : list word) : env :=
  fun n => if Nat.ltb n 32
           then getr regs (Z_to_bv 5 (Z.of_nat n))
           else nth (n - 32) vals (Z_to_bv 64 0).

Lemma regs_ok_Eplus : forall regs vals, regs_ok (Eplus regs vals) sr_id regs.
Proof.
  intros regs vals r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r. unfold getr. rewrite Hr0. reflexivity.
  - unfold Eplus. rewrite <- (ridx_roundtrip r) at 1.
    pose proof (ridx_range r) as Hlt.
    set (n := ridx r) in *. clearbody n.
    cbn [edenot].
    do 32 (destruct n as [|n]; [reflexivity|]).
    exfalso. lia.
Qed.

(* ######################################################################### *)
(* 3. The symbolic stepper                                                   *)
(* ######################################################################### *)

(** Deep side conditions.  The executor NEVER guesses and never fails on
    a semantic question: whenever it needs a fact it cannot decide by
    closed arithmetic, it records the fact and carries on.  The caller
    discharges a *batch* of them at the end.

    - [SCBr] — a branch decision (the caller's branch script says which
      way; the path condition is recorded).
    - [SCFlat] — "this address is [base + offset] with no wraparound,
      and the [n] bytes after it stay inside the address space".  One
      [lia] from any [Footprint.covers] fact.  Emitted at every memory
      access; the ones a STORE emits enter the state invariant
      ([log_flat]), which is what lets a later load decide same-base
      overlap by [Z] arithmetic alone.
    - [SCDisjoint] — "these two byte ranges do not overlap" (and neither
      wraps).  Emitted for every log entry a load has to look PAST.  One
      [lia] from two [Footprint.covers] facts and a [rg_disj].
    - [SCStoreOk] — "this range is writable".  Stated against the
      ORIGINAL memory: [mem_denot_grows] + [StoreOk.store_ok_mono] lift
      it through the whole store chain, so [Common/StoreOk]'s
      [solve_store_ok] closes it exactly as it does elsewhere, without any
      peeling.
    - [SCReadBase] — "the load fell through the entire log; here is what
      the base memory holds there".  This is the hook for the per-image
      [rdn] facts ([ArgvEnv.rdn_wmem_stack], [read_argc], an image's
      [srom_*]).  The loaded word is normally the fresh variable
      [EVar i], but the caller's READ SCRIPT can NAME it instead (see
      [sym_step]'s [rds] argument): naming a reloaded return address
      [ELit 0x11020] is what lets the [ret] two instructions later
      resolve to a concrete pc, so a musl wrapper's whole epilogue stays
      inside one block. *)
Inductive sidecond : Type :=
| SCBr       (taken : bool) (c : branch_cond) (a b : expr)
| SCFlat     (a : saddr) (n : nat)
| SCDisjoint (a1 : saddr) (n1 : nat) (a2 : saddr) (n2 : nat)
| SCStoreOk  (a : saddr) (n : nat)
| SCReadBase (a : saddr) (n : nat) (e : expr).

(** "[a] is [base + offset] literally, and [n] bytes fit above it." *)
Definition sc_flat (E : env) (a : saddr) (n : nat) : Prop :=
  (0 <= bv_unsigned (bdenot E (a_base a)) + a_off a)%Z
  /\ (bv_unsigned (bdenot E (a_base a)) + a_off a < 2^64)%Z
  /\ (bv_unsigned (bdenot E (a_base a)) + a_off a + Z.of_nat n <= 2^64)%Z.

Lemma flat_u : forall E a n, sc_flat E a n ->
  bv_unsigned (adenot E a) = (bv_unsigned (bdenot E (a_base a)) + a_off a)%Z.
Proof.
  intros E a n (H1 & H2 & H3). unfold adenot, v_addi.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod. apply Z.mod_small. lia.
Qed.

Definition sc_denot (segs : list Segment) (base : word -> option byte)
                    (E : env) (s : sidecond) : Prop :=
  match s with
  | SCBr t c a b => branch_taken c (edenot E a) (edenot E b) = t
  | SCFlat a n => sc_flat E a n
  | SCDisjoint a1 n1 a2 n2 =>
      (bv_unsigned (adenot E a1) + Z.of_nat n1 <= 2^64)%Z
      /\ (bv_unsigned (adenot E a2) + Z.of_nat n2 <= 2^64)%Z
      /\ ((bv_unsigned (adenot E a1) + Z.of_nat n1 <= bv_unsigned (adenot E a2))%Z
          \/ (bv_unsigned (adenot E a2) + Z.of_nat n2 <= bv_unsigned (adenot E a1))%Z)
  | SCStoreOk a n => RiscvSemantics.store_ok segs base (adenot E a) n = true
  | SCReadBase a n e =>
      exists bs, rdn segs base (adenot E a) n = Some bs
                 /\ bytes_le_to_Z bs = bv_unsigned (edenot E e)
  end.

Definition scs_denot (segs : list Segment) (base : word -> option byte)
                     (E : env) (l : list sidecond) : Prop :=
  Forall (sc_denot segs base E) l.

(* ------------------------------------------------------------------ *)
(* THE FOOTPRINT INTERFACE                                             *)
(* ------------------------------------------------------------------ *)

(** These two lemmas are the whole contract between the executor and
    [Common/Footprint]: state a binary's memory layout ONCE as a handful
    of [region]s with pairwise [rg_disj] facts, and every [SCFlat] /
    [SCDisjoint] the executor emits is discharged by placing its address
    in one of them.  A Hoare-style frame rule can consume the same
    [covers]/[rg_disj] facts for its separating conjunction; neither
    side needs to know about the other.

    The interface is deliberately stated on the CONCRETE address, so a
    moving bound (a bump allocator raising [cur]) is absorbed by
    [Footprint.covers_mono] instead of re-proving anything here. *)
Lemma sc_flat_of_region : forall E a n r,
  rg_wf r -> (1 <= n)%nat ->
  (rg_lo r <= bv_unsigned (bdenot E (a_base a)) + a_off a)%Z ->
  (bv_unsigned (bdenot E (a_base a)) + a_off a + Z.of_nat n <= rg_hi r)%Z ->
  sc_flat E a n.
Proof.
  intros E a n r (H0 & H1 & H2) Hn Hl Hh. unfold sc_flat.
  assert (1 <= Z.of_nat n)%Z by lia. repeat split; lia.
Qed.

Lemma sc_disjoint_of_regions : forall segs base E a1 n1 a2 n2 r1 r2,
  rg_wf r1 -> rg_wf r2 -> rg_disj r1 r2 ->
  covers r1 (adenot E a1) n1 -> covers r2 (adenot E a2) n2 ->
  sc_denot segs base E (SCDisjoint a1 n1 a2 n2).
Proof.
  intros segs base E a1 n1 a2 n2 r1 r2 Hw1 Hw2 Hd Hc1 Hc2.
  cbn [sc_denot]. repeat split.
  - exact (covers_nowrap r1 _ _ Hw1 Hc1).
  - exact (covers_nowrap r2 _ _ Hw2 Hc2).
  - exact (covers_disj r1 r2 _ _ _ _ Hd Hc1 Hc2).
Qed.

(** Same region, disjoint offsets: the case the executor decides by [Z]
    arithmetic.  Kept as a lemma so a caller that wants to discharge an
    [SCDisjoint] between two same-region accesses has the same shape. *)
Lemma sc_disjoint_same_region : forall segs base E a1 n1 a2 n2 r,
  rg_wf r ->
  covers r (adenot E a1) n1 -> covers r (adenot E a2) n2 ->
  (bv_unsigned (adenot E a1) + Z.of_nat n1 <= bv_unsigned (adenot E a2))%Z
  \/ (bv_unsigned (adenot E a2) + Z.of_nat n2 <= bv_unsigned (adenot E a1))%Z ->
  sc_denot segs base E (SCDisjoint a1 n1 a2 n2).
Proof.
  intros segs base E a1 n1 a2 n2 r Hw Hc1 Hc2 Hd.
  cbn [sc_denot]. repeat split;
    [ exact (covers_nowrap r _ _ Hw Hc1)
    | exact (covers_nowrap r _ _ Hw Hc2)
    | exact Hd ].
Qed.

(* ------------------------------------------------------------------ *)
(* Load resolution against the log                                     *)
(* ------------------------------------------------------------------ *)

(** Walk the log (most recent first) looking for the [n] bytes at
    [SA b k].

    - SAME base: the offsets decide.  Exact same address and width 8
      (the only width whose stored bytes read back as the stored word
      with no masking) is a HIT.  Provably-disjoint is a skip, decided
      by [Z] arithmetic with NO side condition — this is the case that
      makes a spill/reload frame free.  Anything else (partial overlap,
      a narrower read of a wider slot) STOPS the executor.
    - DIFFERENT base: an [SCDisjoint] obligation and carry on.  Two
      argv-derived pointers, or a heap pointer versus [sp], land here.

    Result: [None] = stuck; [Some (Some e, scs)] = hit, value [e];
    [Some (None, scs)] = fell through to the base memory. *)
Fixpoint sm_lookup (log : list sentry) (b : sbase) (k : Z) (n : nat)
  : option (option expr * list sidecond) :=
  match log with
  | [] => Some (None, [])
  | SE (SA b' k') w v :: rest =>
      if sbase_eqb b b' then
        (if (Z.eqb k k' && Nat.eqb n 8 && Nat.eqb w 8)%bool
         then Some (Some v, [])
         else if (Z.leb (k + Z.of_nat n) k' || Z.leb (k' + Z.of_nat w) k)%bool
              then sm_lookup rest b k n
              else None)
      else
        match sm_lookup rest b k n with
        | Some (r, scs) =>
            Some (r, SCDisjoint (SA b k) n (SA b' k') w :: scs)
        | None => None
        end
  end.

Definition msize_bytes (sz : msize) : nat :=
  match sz with SZ1 => 1 | SZ2 => 2 | SZ4 => 4 | SZ8 => 8 end.

(** Sign-extend a 32-bit value using the ALU primitives the executor
    already denotes: [sext 64 (alu32 ADD (low32 x) 0)] IS [v_lw x]. *)
Definition mkSext32 (e : expr) : expr := EAluw ALU_ADD e (ELit 0).

(** One instruction.  [None] = "not modelled, stop the block here";
    otherwise the new state, the side conditions it assumed, and the
    unconsumed tail of the READ SCRIPT.

    [rds] is to loads what [dirs] is to branches: an optional caller
    supplied name for each value the block reads out of the BASE memory.
    An empty script gives a fresh [EVar]; a supplied
    [expr] is used instead, and the [SCReadBase] obligation is stated
    against it, so the caller pays exactly the same [rdn] fact and gets
    a value the executor can go on computing with. *)
Definition sym_step (i : instr) (ss : sym_state) (rds : list expr)
  : option (sym_state * list sidecond * list expr) :=
  let g r := sr_get (s_regs ss) r in
  let p := s_pc ss in
  match i with
  | OpImm op rd rs imm =>
      Some (sset ss rd (mkAlu op (g rs) (ELit (bv_signed imm))) (p + 4), [], rds)
  | ShiftImm op rd rs sh =>
      Some (sset ss rd (mkAlu op (g rs) (ELit (bv_unsigned sh))) (p + 4), [], rds)
  | Op op rd rs1 rs2 =>
      Some (sset ss rd (mkAlu op (g rs1) (g rs2)) (p + 4), [], rds)
  | OpImm32 rd rs imm =>
      Some (sset ss rd (EAluw ALU_ADD (g rs) (ELit (bv_signed imm))) (p + 4), [], rds)
  | ShiftImm32 op rd rs sh =>
      Some (sset ss rd (EAluw op (g rs) (ELit (bv_unsigned sh))) (p + 4), [], rds)
  | Op32 op rd rs1 rs2 =>
      Some (sset ss rd (EAluw op (g rs1) (g rs2)) (p + 4), [], rds)
  | Mul op rd rs1 rs2 =>
      Some (sset ss rd (EMd op (g rs1) (g rs2)) (p + 4), [], rds)
  | Mul32 op rd rs1 rs2 =>
      Some (sset ss rd (EMdw op (g rs1) (g rs2)) (p + 4), [], rds)
  | Lui rd imm =>
      Some (sset ss rd (ELit (Z.shiftl (bv_signed imm) 12)) (p + 4), [], rds)
  | Auipc rd imm =>
      Some (sset ss rd (ELit (Z.shiftl (bv_signed imm) 12 + p)) (p + 4), [], rds)
  | Jal rd imm =>
      Some (sset ss rd (ELit (p + 4)) (p + bv_signed imm), [], rds)
  | Jalr rd rs1 imm =>
      (* the jump target must be a literal for the pc to stay concrete *)
      match g rs1 with
      | ELit z => Some (sset ss rd (ELit (p + 4))
                             (Z.land (bv_wrap 64 z + bv_signed imm) (-2)), [], rds)
      | _ => None
      end
  (* ---- loads: ld, lwu, lw, lhu, lbu (lh/lb are not modelled) ---- *)
  | Load sz sgn rd rs imm =>
      let n := msize_bytes sz in
      match to_saddr (g rs) (bv_signed imm) with
      | None => None
      | Some a =>
          match sm_lookup (s_log ss) (a_base a) (a_off a) n with
          | None => None
          | Some (Some v, scs) =>
              (* a hit is only ever an 8-byte slot read back whole *)
              match sz, sgn with
              | SZ8, true => Some (sset ss rd v (p + 4), SCFlat a 8 :: scs, rds)
              | _, _ => None
              end
          | Some (None, scs) =>
              let i := s_next ss in
              let rv := match rds with [] => EVar i | e :: _ => e end in
              let rds' := match rds with [] => [] | _ :: t => t end in
              let scs' := SCFlat a n :: SCReadBase a n rv :: scs in
              let mk e := Some (SS (p + 4)
                                   (if bv_eqb rd 0 then s_regs ss
                                    else sr_upd (s_regs ss) (ridx rd) e)
                                   (s_log ss) (S i), scs', rds') in
              match sz, sgn with
              | SZ8, true => mk rv
              | SZ4, false => mk rv
              | SZ2, false => mk rv
              | SZ1, false => mk rv
              | SZ4, true => mk (mkSext32 rv)
              | _, _ => None
              end
          end
      end
  (* ---- stores: sb, sw and sd (sh has no step lemma yet) ---- *)
  | Store sz rs1 rs2 imm =>
      match sz with
      | SZ1 | SZ4 | SZ8 =>
          let n := msize_bytes sz in
          match to_saddr (g rs1) (bv_signed imm) with
          | None => None
          | Some a =>
              Some (SS (p + 4) (s_regs ss)
                       (SE a n (g rs2) :: s_log ss) (s_next ss),
                    [SCFlat a n; SCStoreOk a n], rds)
          end
      | _ => None
      end
  | _ => None
  end.

(* ------------------------------------------------------------------ *)
(* Extra machine-level step lemmas the executor needs                  *)
(* ------------------------------------------------------------------ *)

(** Signed 32-bit load, value exposed.  ([PropExec] has [step_lh]/[step_lhu]/
    [step_lwu]/[step_ld]/[step_lb]/[step_lbu] but only a zero-valued
    [SeqExec.step_lw_zero] for the signed word load.) *)
Lemma b_lw_val : forall v : word, sext 64 (bv_extract 0 32 v) = v_lw v.
Proof.
  intro v. apply bv_eq. unfold sext, v_lw.
  rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned.
  f_equal. unfold bv_signed.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  apply bv_swrap_wrap.
Qed.

Lemma step_lw : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 4%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_lw v))
                  (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm bs v Hfetch Hecall Hdecode Hread Hv.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite (le_word_v _ _ Hv), b_lw_val, b_npc4.
  destruct (is_x0 rd); cbv beta iota; reflexivity.
Qed.

Lemma alu32_add_0 : forall x : bv 32, alu32 ALU_ADD x (Z_to_bv 32 0) = x.
Proof.
  intro x. change (alu32 ALU_ADD x (Z_to_bv 32 0)) with (x + Z_to_bv 32 0).
  apply bv_eq. rewrite bv_add_unsigned, Z_to_bv_unsigned.
  replace (bv_wrap 32 0) with 0%Z by reflexivity.
  rewrite Z.add_0_r. apply bv_wrap_bv_unsigned.
Qed.

Lemma mkSext32_denot : forall E e, edenot E (mkSext32 e) = v_lw (edenot E e).
Proof.
  intros E e. cbn [edenot mkSext32].
  rewrite low32_lit, alu32_add_0. apply b_lw_val.
Qed.

Lemma bytes_le_to_Z_1 : forall b : byte, bytes_le_to_Z [b] = bv_unsigned b.
Proof.
  intro b. cbn [bytes_le_to_Z].
  rewrite Z.shiftl_0_l, Z.lor_0_r. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Word store ([sw]): the SZ4 twin of [SeqExec.step_sb]/[step_sd_val]   *)
(* ------------------------------------------------------------------ *)

(** The interpreter stores [Z_to_le_bytes 4] of the LOW 32 BITS of the
    source register ([Sem.store_val]'s [EStore 32 a (low32 v)]), where
    every other width stores [word_to_le_bytes n v] of the full register.
    The two agree because a little-endian byte list of length [n] only
    ever looks at the low [8n] bits; that is [Z_to_le_bytes_mod] below,
    and it is the only reason [sw] needed a lemma of its own. *)
Lemma shiftr8_mod_pow2 : forall (k z : Z), (0 <= k)%Z ->
  (Z.shiftr (z mod 2 ^ (k + 8)) 8 = (Z.shiftr z 8) mod 2 ^ k)%Z.
Proof.
  intros k z Hk. apply Z.bits_inj'. intros i Hi.
  rewrite Z.shiftr_spec by lia.
  destruct (Z.ltb i k) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.shiftr_spec by lia. reflexivity.
  - apply Z.ltb_ge in Hlt.
    rewrite Z.mod_pow2_bits_high by lia.
    rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma mod_pow2_low : forall (z k m : Z), (0 <= m <= k)%Z ->
  ((z mod 2 ^ k) mod 2 ^ m = z mod 2 ^ m)%Z.
Proof.
  intros z k m Hm. apply Z.bits_inj'. intros i Hi.
  destruct (Z.ltb i m) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - apply Z.ltb_ge in Hlt.
    rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma Z_to_le_bytes_mod : forall (n : nat) (z : Z),
  Z_to_le_bytes n (z mod 2 ^ (8 * Z.of_nat n))%Z = Z_to_le_bytes n z.
Proof.
  induction n as [|n IH]; intro z; [reflexivity|].
  cbn [Z_to_le_bytes]. f_equal.
  - apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
    change (bv_modulus 8) with (2 ^ 8)%Z.
    apply mod_pow2_low. lia.
  - replace (8 * Z.of_nat (S n))%Z with (8 * Z.of_nat n + 8)%Z by lia.
    rewrite shiftr8_mod_pow2 by lia. apply IH.
Qed.

Lemma low32_le_bytes : forall v : word,
  Z_to_le_bytes 4%nat (bv_unsigned (low32 v)) = word_to_le_bytes 4 v.
Proof.
  intro v. unfold word_to_le_bytes, low32.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 32 (bv_unsigned v)) with (bv_unsigned v mod 2 ^ 32)%Z.
  exact (Z_to_le_bytes_mod 4 (bv_unsigned v)).
Qed.

(** Store word, stored VALUE exposed — the [sw] analogue of
    [SeqExec.step_sd_val]. *)
Lemma step_sw_val : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ4 rs1 rs2 imm, 4%Z) ->
  RiscvSemantics.store_ok segs mem
    (v_addi (getr regs rs1) (bv_signed imm)) 4%nat = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4)
    (wbytes mem (v_addi (getr regs rs1) (bv_signed imm))
            (word_to_le_bytes 4 (getr regs rs2))) rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hfetch Hecall Hdecode Hok.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hok; rewrite ?bv_eqb0_is_x0 in Hok.
  rewrite b_addsext.
  rewrite Hok; cbv beta iota.
  rewrite write_to_mem_wbytes, low32_le_bytes, b_npc4.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Log lookup soundness                                                *)
(* ------------------------------------------------------------------ *)

Section WithSegs.
Variable segs : list Segment.

Lemma scs_denot_cons : forall base E s l,
  scs_denot segs base E (s :: l) -> sc_denot segs base E s /\ scs_denot segs base E l.
Proof. intros base E s l H. inversion H; auto. Qed.

(** The heart of the memory model: a log lookup that the executor
    resolved really does describe the layered memory. *)
Lemma sm_lookup_sound : forall base E log b k n r scs,
  sm_lookup log b k n = Some (r, scs) ->
  scs_denot segs base E scs ->
  log_flat E log ->
  sc_flat E (SA b k) n ->
  match r with
  | None => rdn segs (mem_denot E base log) (adenot E (SA b k)) n
              = rdn segs base (adenot E (SA b k)) n
  | Some v =>
      n = 8%nat /\
      rdn segs (mem_denot E base log) (adenot E (SA b k)) n
        = Some (word_to_le_bytes 8 (edenot E v))
  end.
Proof.
  intros base E log. induction log as [|[[b' k'] w v'] rest IH];
    intros b k n r scs Hl Hsc Hlf Hfl.
  { cbn in Hl. injection Hl as <- <-. reflexivity. }
  cbn [log_flat] in Hlf. destruct Hlf as (Hf1 & Hf2 & Hf3 & Hlf').
  cbn [a_base a_off] in Hf1, Hf2, Hf3.
  pose proof (flat_u E (SA b k) n Hfl) as Hua.
  cbn [a_base a_off] in Hua.
  assert (Hfl2 := Hfl). unfold sc_flat in Hfl2. cbn [a_base a_off] in Hfl2.
  destruct Hfl2 as (Hk1 & Hk2 & Hk3).
  cbn [sm_lookup] in Hl.
  destruct (sbase_eqb b b') eqn:Hb.
  - apply sbase_eqb_eq in Hb. subst b'.
    assert (Hua' : bv_unsigned (adenot E (SA b k')) =
                   (bv_unsigned (bdenot E b) + k')%Z).
    { apply (flat_u E (SA b k') w). unfold sc_flat.
      cbn [a_base a_off]. repeat split; lia. }
    cbn [a_base a_off] in Hua'.
    destruct (Z.eqb k k' && Nat.eqb n 8 && Nat.eqb w 8)%bool eqn:Hhit.
    + injection Hl as <- <-.
      apply andb_prop in Hhit as [Hhit Hw8]. apply andb_prop in Hhit as [Hkk Hn8].
      apply Z.eqb_eq in Hkk. apply Nat.eqb_eq in Hn8. apply Nat.eqb_eq in Hw8.
      subst k' n w. split; [reflexivity|].
      cbn [mem_denot e_addr e_width e_val].
      apply rdn_wbytes_hit8. lia.
    + destruct (Z.leb (k + Z.of_nat n) k' || Z.leb (k' + Z.of_nat w) k)%bool eqn:Hdis;
        [|discriminate].
      assert (Hd : (bv_unsigned (adenot E (SA b k)) + Z.of_nat n
                      <= bv_unsigned (adenot E (SA b k')))%Z
                   \/ (bv_unsigned (adenot E (SA b k')) + Z.of_nat w
                      <= bv_unsigned (adenot E (SA b k)))%Z).
      { apply orb_prop in Hdis as [Hdis|Hdis]; apply Z.leb_le in Hdis;
          [left|right]; lia. }
      specialize (IH b k n r scs Hl Hsc Hlf' Hfl).
      cbn [mem_denot e_addr e_width e_val].
      assert (Hskip : rdn segs (wbytes (mem_denot E base rest)
                                 (adenot E (SA b k'))
                                 (word_to_le_bytes w (edenot E v')))
                          (adenot E (SA b k)) n
                      = rdn segs (mem_denot E base rest) (adenot E (SA b k)) n).
      { destruct Hd as [Hd|Hd].
        - apply rdn_wbytes_below;
            [ lia | rewrite length_N_to_le_bytes; lia ].
        - apply rdn_wbytes_disjoint;
            [ rewrite length_N_to_le_bytes; lia
            | lia ]. }
      destruct r as [v|]; [destruct IH as [Hn8 IH]; split; [exact Hn8|]|];
        rewrite Hskip; exact IH.
  - destruct (sm_lookup rest b k n) as [[r0 scs0]|] eqn:Hrec; [|discriminate].
    injection Hl as <- <-.
    apply scs_denot_cons in Hsc as [Hhd Htl].
    cbn [sc_denot] in Hhd. destruct Hhd as (Hnw1 & Hnw2 & Hd).
    specialize (IH b k n r0 scs0 Hrec Htl Hlf' Hfl).
    cbn [mem_denot e_addr e_width e_val].
    assert (Hskip : rdn segs (wbytes (mem_denot E base rest)
                               (adenot E (SA b' k'))
                               (word_to_le_bytes w (edenot E v')))
                        (adenot E (SA b k)) n
                    = rdn segs (mem_denot E base rest) (adenot E (SA b k)) n).
    { destruct Hd as [Hd|Hd].
      - apply rdn_wbytes_below;
          [ lia | rewrite length_N_to_le_bytes; lia ].
      - apply rdn_wbytes_disjoint;
          [ rewrite length_N_to_le_bytes; lia | lia ]. }
    destruct r0 as [v|]; [destruct IH as [Hn8 IH]; split; [exact Hn8|]|];
      rewrite Hskip; exact IH.
Qed.

(* ------------------------------------------------------------------ *)
(* One instruction                                                     *)
(* ------------------------------------------------------------------ *)

Lemma sym_step_sound : forall E base rom ss ms i ss' scs w rds rds',
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (i, 4%Z) ->
  sym_step i ss rds = Some (ss', scs, rds') ->
  scs_denot segs base E scs ->
  st_ok E base rom ss ms ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms'
              /\ st_ok E base rom ss' ms'.
Proof.
  ltac2:(KReplay.run1z (kr_t_SymExec ()) [] "#5AEp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000g001WS10g002:S11g002XS12Q!s%1g003=S13O1O1S14O1S15!s2%6O1S17O1S18O1S19g003bS1:Q10Q11Q15O1S1;O1S1<O1pB1000S1=Q1=g004DS1>g0063S1?g007:S1@Q!s9$7fS1Ag008FS1BO1!st'!t<$CO1S1DQ!sF$:4S1EO1Q1AQ1EO1g00;^S1FQ1:Q1D!s6$<8p,4segsg00=:S1GQ18g00=`S1Hf7O1O2O2g00?HS1IQ1Df2O2O3Q1Fg00?jS1Jg00@Jf3!sr$AJS1K!sD$Q1:g00AjS1LQ1@g00BJS1MO2S1NO1S1Og00BhS1Pf4O1Q1IQ1Ng00CYS1QQ1@Q1Mf7g00D9S1RQ!vm%SO4!tG&!u2$L!s%$>!uN$BO1O2S1T!u['O2S1UO1S1Vg00DWS1Wf8f:f4O3!t8$UQ1QQ!sT,!s4$!so+f7f6O4f3!t<%g00FCS1X!v@&f=f>f7O4g00H0S1Yf?f>f=f<f;O5g00IYS1Zg00J3Q!y?$J_S1[!y6$!y-&\O1S1]Q19O2S1^Q1^g00KDS1_!uL$?f=g00K_S1`p,2fxf0Q!wS$Q1Hf>O1!wL$M@S1afAf@g00NmS1b!s@$3f?O5O3Q1_g00PVS1cfAg00RAS1df>O1f0!uA$SkS1efAQ!s\&2O2O2i204regspB0120Q1ZQ1?!s%$_!xQ%UWS1fQ1?!xM$V_S1g!v&'>!t_$W[S1hQ1?f0O2S1iO3Q1YfBfAf@f<f0O5O2i213ms'!t/$1O2f0Q1^Q!ui+?Q!ud6@O1O2Q1afCfBQ1b!s6$3fA!uZ&Q1cfCQ1df@!uP%Q1efC!sM'!uK$!t,,@!t,+1!t,,A!t,'D!s^%A!t,$B!t,-DQ1dfAO1f1!t,%D!sM'!t'$!vB0Q!v=&Q!v8,BO2Q!v%'FfEfDf@!v%%!uz/!tm$B!tm+3!tm,C!tm'FfEQ1b!s6$3fDO5!x3$XcS1j!tL$!s`&4!s`,D!s`'GfFQ1b!s6$3fEO5!t|'cfHQ1dfEO1f5O3S1kQ1efHQ1bf!|E&l!uVG2!uV-JfIfHfDf0O5S1m!uY,!#4x$i222m!yr%!w[%cfGQ1dfDO1!}E%efG!tw'!w~'kQ1l!tRD!ut+7!ut,G!ut'JfIQ1b!s6$3fHO5!t}+m!wI1cfJQ1dfGO1f7!t[%KQ1bfH!sn'L!s6%IO!xt$=Q1@!tZ$OQ1PfF!#4e&Q!#4`'0Q!#4S/VQ1Wf1fLfF!#3~GIfHO4fEO4O2S1nO3!uyM>!uy,NO1O2f4fO!uk-YfQfPfOfK!zB1S1oi232HspB1123i242Hd!s2$4fHQ10Q1]O1S1p!#9P&!#;/$\O1S1q!#4|$rO1S1s!v1,I!v14g00YAS1tf1f0O2!v=5Q1tf2f1O2fOfI!vDHLfKO4fH!vD%u!{w$YmS1v!sv$!sX'VQ1:!so$!s7%f0Q1L!sy0!s>'f0i251pi261ln2001125000120125126S1wfKi271on101127000210!sL$i281e!vk$8S1x!u1Eg00ZJS1yfPf3g00\2S1zg00]\S1{g00^<S1|Q1r!|k%R!w6'[!#92'}O1S1~O1S20O2S21!sx$^dS22Q1HfPO1Q1SO2S23O4g00_AS24!#;`$4fJO4O2!v{FMfLO4fI!v{$25f0O6!wp$!vL&JfIO3S26Q!w4,B!w43B!w4:!s>,!t<+!s>+1f0i291s!wG39126!w[827Q!uR&!w\5!wW&28!ueEQ1yfQf4Q1zQ1{Q!wC%3O2Q!v~%9O1Q!vy%Q!vy+:O4Q!vt,K!vtJNfM!wJ'S2;f1!vt,BO1!sv'fMO3S2<!vz'>!vu->!vp5>!vk5>f1f1!vaM=g00_aS2>!u[&S!u[+?Q1J!t8'g00aPS2@Q1]f6g00b=S2AQ1]g00b`S2Bg00c>S2Cg00cZQ1]Q2BO2dO3S2DO3S2EQ1dfS!sm$d=S2F!s5,egS2Gf6O1!wD05!wD+HO1S2IO3n010!s#$20000Q1b!sf&gOS2JfSO1O4!xr41!xr%!xoIRf5!tQ04!tQ+K!xo+R!v:+LO4S2M!xr-L!xrJOfN!yH'S2Nf2!xr&>Q2MfO!#5g%>Q1yfSf6Q2IQ2?O4fPO3g00i9S2O!sD&Tf7!t|06!t|+P!t|+T!t|+QO4!s^$!z'5QO3S2R!~;/PfOO3S2S!#9lLH!#9l+XO1O2S2Tf>fY!#9o'S2UQ1Yf[fZfYf3!#9r0!#>[$!#>a&:3s!#DM%:S2V!t~7PO3S2WQ2O!s@3!x9,!#Hq'XfYf0O4S2X!uV/Q!sj%Y!uVMI!uV,Y!uV%Zf?fZO5O2S2[!uY&\Q1Yf\f[fZQ1yfYf<!we0;!we+]!we+Y!we+^O4!v47i2;3HscpB112;i2<3sc!#Aw$<!u[-WfX!zD,S2_Q2Sg00iUS2`!uU,!wG-Q1yfXf;!tl0:!tl+a!tl+X!tl+bO4S2c!to/!v8'!~~$^Q!~t%:Q!~I%dfGg00ioS2efGf:g00kRS2f!t<,9!t<+gO1S2hO3S2i!~=1g00m4S2j!w?,W!w?%k!tb&lf=fXO5S2mg00nWS2n!x1AGQ2k!sY%O2S2oQ1hQ1?Q2m!#?j$Y!zX$XQ1yfWf:Q1zQ!ti%p!v&&W!v&+qO4S2rQ2mO5g00o2!t+$!wQ'!t3'fRf:f9fOfNf8O<Q2`Q1^!#LX-!v]8;Q2A!#66$Q2CO3S2sO3S2tfHQ2efHf;Q2fQ2aO1!#5`32jQ2T!tm&u!}-%!#M_5Q2c!#FJ&!za$b!s7$S2vO3!}`$!#L]&[Q1d!sA$!#Me&[Q2v!#Ma$!#O~&!xb1!tu$wfGQ!x23S2xQ!w]&!uh,2xQ!x&'!s:/!tt,r!xV%yQ1a!zl%b!s:$S2zO3S2{!x0$!tz'Z!tz$rO1Q2x!t{%ZQ2zO2O2S2|g010WS2}Q1=!tO6O4!s80yQ2{O4fXfXQ!sX&=Q1?!#Yy%2~!sd1O3!sb1O3f=Q2{!s`$9Q1=Q2~!s`&30!sP-O2S31Q31Q2lQ2yg0114S32Q19Q3!#5V%S33Q31O2g011NS34!z9035!vi$9!se%O3eO8Q32!t=${O2!s3'fXO2S36O8!wA$!vA$!#=Y'Q2wQ1d!sx$!#<o$!s0$Gf:O1Q2p!yn5!vr+1b!}5&37g013<S38!wB$fWO1fGf:Q2hQ2pf?!tQ$9Q2hO2O8f>O4Q2|eO4!s$%i2=1H!yY$=!s+$;fQf0fIO7!s:%fQf0O6!s2&0O1pB2!s0:!sJ$3!s+$4i2>3imm!s3$>i2?2rd!s2$?!#K,&pQ!#K]B14kS39!#K];39!#K]0uO3Q!#K&1x!#?FHPf3Q1zQ22Q21!#Hv%O2O1Q23!#Dz/!#Hp$!#HB%!#H13!#FLQ22Q29!#F8%!t;%!#F76!#Ea%!#EJ<2=Q2>Q!#D>/Q!#CY'Q!#CT'Q!#CO+22Q2H!#D|%O2O1S3:!#CI9Q!#CDo22Q2K!#C0%!ug%LO4S3;!#C/3!#BY/3;!#BY43:!#BY'Q!#BT222Q2P!#B@%!t4%QO4Q2VQ!#@$@2XQ!#?]1!#>t822Q2]!#?T'O1Q!#>_:!#>X$!#>Q%2_Q2SQ!#>4D22Q2a!#C2'O1Q2bO4S3<!#=w>dfGQ!#=e&15WS3=Q2kQ2gO2S3>O3S3?!#3C2!#=7&3@Q!#=20!#<k'3@!#<k;2Q2g!#>3+3AO1S3BQ2qO4S3CQ3@O5g017;!#<kg!#<P,3=Q2TQ2aO2!#5c4!#<H=3<!#<H13<O1S3D!#<H63<!#<H-3D!#<H6wfGQ!vo3S3E!#<;43E!#<;43E!tg-C!v^%F!#<;,3CO1S3GO3S3H!#<;43CO1Q3E!#8G&3GO2O2S3IQ!#<63!tJ&!#<6,3EQ3FQ3H!#<6/!#<&,!sX$!#<&,!sV$O3f=Q3H!#<&%!#;v,3EO2S3JQ3JQ2l!t#$2Q33Q3JO2Q!#;Q-3F!#;Q-3H!#;Q$!#;GT3B!xb4!u~$37Q!#;423>Q3Bf?g018bS3K!u/$!#__&3AO2g019>!#=R&2gO2O4!t~%g01:mS3LfZQ3BO2Q3>!u2$f>O4Q3I!#;p'!#;kr!#;d$!#;^3!#`Z$[Q!#`R%3MO1!#;pA<WS3N!#;p<N!#;pr3O!#KS&PO1Q1|Q3Mf!|>$!#;w}:O!#[3/!tB$3!tB4!#;~P!#YM+!su$5!|c%O!#<<M?O1S3P!#<0~!#<0+LO!#X</!u%$4!ux%S3Q!#<7AQ!#<75PQ3O!#<7:QO!#WS/!t;$6!w5'!#<>k^O1S3R!#S}-!t7$;!t7%!#<HlbO1S3S!#SG-!t6$:O2S3T!v_%U!#<UHQ2lO3S3V!#Ru21=CS3WQ2k!t%&9O2S3XO2S3Y!#<_&Z!#<_;Z!#<_;qO1S3[!#RL,3X!t}%\Q3ZO5g01>d!#<\r2u!#6p4WQ2TQ3TO2!#<\=U!#<\2UO1S3]!#<\7U!#<\/]!#<\;!w-2S3^!#<\5^Q!w''!s:/!tg,\!#<\$_!#<\-\O1S3`O3S3a!#<\5\O1Q3^!#<\'`!~w%b!#<\5!tJ%!#<\-^Q3_Q3a!#<\;^Q3Y!#<\-^Q3_!#<\$a!#<\5^O2S3cQ3cQ3Y!t#$!#<\$cO2g01@M!y,/!#<j%!sN$!#<j/a!#<j[[!xx5^!#<j82lQ3[f?Q!#<e$2l!wE&2qO2Q35!#<W&Q!#<R$[O2!|V$!#<R'b!#<R~!#<R6!#<U'~O1S3dO1S3e!#<S+KO!#<S5B9S3ff2f!zw&!#<U4ff3f2f1O3fQfKO3Q2;O3g01BeS3gQ1dfRO1f3O2S3hQ1E!wb$E!t^%F!s6$g!#9U%f4O2S3i!t4%E!sD0UO1f6O2S3j!sD%!tI%EQ1Vf1!#9BHWf9Q3[g01DOS3kQ22g01DmS3lQ18!t[%|Q3df7O2S3m!yz$ES!$/D,3n!#<^1QO4!sL$F1S3oQ1!~P$pQ!s%-i2@1xi2A1zi2B1ni2C2opi2D1ai2E1bn0112@00061112A1012B3012C12D12E!s1D!#lFESfRO4fOO!vu$qO!#}K0!#iw-U!#|k13r!#|e&F2Hg!s2$Ff1Q1M!wZ0VO1!vM%sQ1zf0!$#n$!w_%!wWMQ!wR$Q!wM%1O2Q3mO2Q!w49!uiFTfSO4fP!ui%t!#Cu4!#|k5wfS!#wP:!u?IXf:Q3S!u?02!yf+8O2S3u!uI7R!uIJUfT!uw'S3v!#{>2RfQO3S3w!#E:YYf;Q3R!u203!u2+9O2S3x!u27S!u2JVfU!u`'S3y!#yT:UO3S3z!#F0@!tp/5!tp+;O2S3{!tp&S3|!#8+/@Q1]f=Q2DO3Q1df[!#86'!s0$Gf=O!#[^&1H!s:$!#c[$}O1S3~!#FW6!s^$Jf[!#FWdZ!#YL'1HfZ!tI'40O1!u_04!u_+:O2S41!wQ+S42!wT-T!wTJWfV!x&'S43!#GJ,42fW!#GJ-[f=Q3~Q3|O4fX!#GJ-\f>!u-,\!u-+4!u-26!u-+<O2S45!yY,1!#x@7Y!tK&!{:&XfWO3S46!#ueLP!#qL+`O1O2S47fFfa!#x=+48Q1Yfcfbfa!#x=>!s:$:!tq7!u}'!#In9!#uS+`faf0!#>4%!uF&Y!sd$!uCLQ!uC,aO1O2fGfb!$5H/dfcfbQ1yfafC!wU,a!wU&!wR2;!wR+AO2S49!wR+!#K&C!uJ,_f`!z,,Q46!#K?/!vy-Q1yf`fB!tb,`!y9+:!te2:!te+@O2S4;!{A-<!#w~CA!~3$fOQ2efOfAQ!#w<-_!xn%=!tF&>O3S4?!#Kz3FSS4@g01H5S4AfO!tS%B!t`&?O2S4CO2S4DfEf`O5S4EQ!#wuBOQ4=!sT%O2!#LL%4E!#LL&bfaf`Q1yf_fA!v<,_!v<+FO1S4G!v?09O2Q4C!#51&4HO4S4IQ4EO5g01IV!#Li/!tJ'fZfAf@f?fWfVf>O=!#x6IBQ2sO3fPQ2efPfBQ2jQ47!yb%!#5\24@Q4AfP!yb%JQ4;O2!|w%!#M-64!#bd'!zn$b!s7$S4KO3!}Q$!#K?&cQ1d!sA$!#M-&cQ4K!#x-;A!#x-$4LfOQ!xG3S4M!#M;44MQ!x6'!s:/!tt,I!yH%NQ1a!{'%b!s:$S4OO3S4P!xA$!tz'b!tz$IO1Q4M!t{%bQ4OO2O2S4Q!#M;4!tJ&!#M;,4MQ4NQ4PO4f`f`!#M;4!sX$O3!sV1O3fEQ4P!#M;44MO2S4RQ4RQ4DQ4N!#M;%4RO2fGf@O!#^}$9Q4BQ3Lfb!#C?%_O1f@!w#$!#5&$!#CW&`O1fAO2!#HJ&9Q4AfQfBO2S4SQ3Lfdf0O2O!#J}$8f0Q1zf:O1f9!#9>%9Q4JQ3Lfc!s?&!{c%jQ19!w3%!#49$9!sR&!s9$g01K;f0!}-&!t8$TO2O2!#cA&!{v-<O2Q4T!#3,&!tU'Eg01Laf;Q4!|>$Sf0O6i2G3Hg!#M$$G!s+%!tn'D!t#&4HO2O!#Lf%!s=$4N!#PF-4P!#z],`!s2$!#PM$b!#?G-4L!vk&!#?=%!s0$GfAO1Q4G!|H5!yF+1b!#4S$Q38!yf$!wV$OfAQ4>Q4GfG!#PX%4!#f?&4FO2Q!#|i$!#38&!#Pd-bQ4GO2Q4!#f8%FO4Q4Q!#Pd8Yf0fQ!#Pd'Y!#PdUF!s+$Af0O1g01NQS4U!tX$EQ3sg01O0S4V!#J%/3pQ3t!y~&!s4$!#Cc&p-0f0g01PZS4Wg01Q7S4X!#B4/!s#$S4Y!z-%S4ZQ2CQ!#G$%!sY%SS4[!#<FLJ!#8s+Z!~Q%\f@f[!#>c,]Q1Yf]f\f[fW!$R22O2!v'%S4^!v-4B!v-&R2S4_!|M$!#Qt0ZO1f;O2S4`g01R^!#SQ&!vC/!#CDDXfW!#Cr&S4a!vq/!v8%!shEYfXO4fU!sh%b!vf&Q!vaON!va,^O1O2fDf_!#@%/af`f_f[!v[;!vX%S4c!v[%i2H2e!sM%Hi2I2e!#Gk$I!s+$C!#Vp'!vr2!vd$THS4d!vg-!sy'!ss%!sm7g01V2S4e!sr5V^S4f!srPQ!sm7XHS4g!smPn0112801!#UZ&112B31!#UD+!s1Cf0f2!vy&F!s+$8!t-$!#[G/i2J3rs!vw%J!s+$?!v0-Z!#[[1[Q1}O1O1O!#q/,MO!#[Z5ZdS4h!#[=$!#Fm$!#[\34hf4!#[^%4fSfMO!$R`FPfO!#l5&S4i!{KWQfPO4fM!sh%j!{KWF!{K,V!{K$<fW!{K0YfXfWfS!#3$<k!wM7K3rs!sT%K!wS%i2L1!y9%L!vg,g01[PS4lQ1J!w`&!#`,-O!wQ7\<S4m!w2'f0O5!wS7mf5!wU+5fU!#oz$!vkDRfQO4fN!vk%n!yH$\hS4o!#[H,!#V,+2O2S4pO2Q1:g01^TS4qO1Q32Q1:Q4qO1f0O2S4r!tc$!s8%Q!sp+W!#a4$!sp&3O2S4s!vr$3!sR%!s[8Y!#aK$!s[&5O2S4t!s['!uo%!sa%Vf1!$jt&:!u\&!uV%O2S4uQ1Vg01`?S4v!#U;%g01alS4w!#7|%cVS4x!s2&e?S4yf;O1O4!sv6Q1Vf0!s;%!tD%4lQ1Vf?!#aM+1JQ1Vf>!#U|H_f=f0Q4FO4S4zg01fnS4{Q1Bg01gNS4|f4g01i<S4}Q!s%7g01i[S4~O1O1S50!s,%!~:$!s1%2O2f1O3O4fYO4O2Q3pi2M3sgnn0112M00020100i2N2sz!s:$N0004!#=-$0!uS'>!uJ&=!#:dG!#ys+^O!#Lk%53!#ZT4<!#I[$54Q1d!sP$!#B@$!s0$Gf<!w8&EQ1EfXQ4VQ2Jf^O1O1f1i2O3rds!#?/$O!#B\$20128126S55!#Zu6^O1Q4}!sj+S56O4S57Q!w2$Q4|f3Q4y!$mj$Q!wF'j:S58!s?+Q55O3!#8D$S59O4!tl'!#Wv&Q24!s0%0i2P1t!tk7PS5:!|u$5;!wE-001S5<Q5<!w'+!w$H!vq1!vd=g01khS5=Q55!$HT5!v9&!v,%>Q!uO$!ts%Q!ts0101!tm+5;Q3p!yV1!yP-1!s$%i2Q1v!#Cq-112Q01i2R2p0!$Zp%R00012112712<Q3p!sU%@!sU'R00!s;5D00Q43O!#YaML!#89+!#v%$5?fBf]!#DA+5@Q1Yf_f^f]fY!#jD15A!#jD&S2Ha!s2$Sf1!#4[:Z!#jL$!#4[%6O2S5BO2Q1IQ4qf0O2S5C!#4f/uQ1VQ!#4A'Q4wf1O1Q4x!s,%!#42~!#42+4z!{k,5Q!#37&S5D!#3:,!x[<!#3,_!}5/4!}52Q58!s:+!}00E!z_+S5F!|T3GQ5G!|TN5>Q!sv-Q!sv0!{W0F!{WF!{R5!{LM4a!#SL'2jQ3Lf_!yg&\O1f9O2S5HO2S5IQ3uO2S5J!#Sh'f0Q2jQ4Af!$'t$5KQ3xO2S5L!#SA&!sM%Q4AfL!so%MQ5IO3g01mTS5N!so+O1S5Og01nOQ19Q!s1$oA!s>$O3S5P!te&`!te&]O1f:O2O2S5Q!t@&RQ5LQ5Rg0202S5S!t#$MQ19!|A$>S5T!s/$@S5Ug020_S5V!t7$TQ5OQ5V!sR%!tY$MO1Q5OO4S5WO4S5Xg021FS5YQ5UQ!s4$2<S5Z!sc'WQ5Z!sc&5Og0233S5[!uF&\O4O4O3S5]Q2jQ5KQ5Qf0Q3xQ3xg023bS5^Q1M!u6$O:O7i2T5lemma!vX$TfDf9!#@i%9Q5JO2O2g024NS5_f_f!ur$`g0268S5af_Q5HQ3u!#BX$!#Xy'5`!tG$M!w}$O3!#3<:^!#PH$Q41O2Q!#3$<_!#3$6?!#3$PC!#3$2B!#@4HcfAf0!#=k%cO!#WF'5DO4f]!#3'PB!tH&A!#?2Qb!#?2'b!#?24@!#?2%cQ1d!sP$!#;L$!s0$!#^b%!#?2&\!#?2%b!#?2$!#?'9d!#;p6b!#?''!sc$S5eO4!#4q1B!#4q5BO1Q5d!#4q+f!#>{3\!#>{+!#>v9g!#5H$h!#5H2iQ5i!vo+!#>vH!v]0!vP>5=Q5d!#>q8bO1Q!us$!uB$!tk%Q!tk0!#6=+AQ5h!#6=~00!#LRE\f[O4fX!#MH,9Q5_fcf2O2!#6@%Pf=O2Q45!sH%!#?CJR!#?C+bO1O2fHfc!#PV/efdfcf_!#?=0i2U4Had!$&`$U!#?H$!#?B%3g027j!$&e&!#312aO1f>!#?G'=!#du$IQ4qg029US5j!$1{$!#O~-!#3K0!{%$wQ5jf2f1O2S5kO1Q4xQ!s-%!z~%!#3VMF!#3V2E!#3VHffD!#3V'f!#3V+!|Z'Q5jf6f5O2Q!#L/,`!#3nPE!t`&D!#3nQe!#3n'l!#3n4C!#3n%mQ1d!sP$!|D%!s0$GfC!#3n-_!#3n%e!#3n?n!|m7e!#3n'!sc$S5o!v:25f!~l$pQ4y!%4e$!#3x'Q!s;+Q5n!#3y+q!#3y3_!#3yCr!#3y$s!#3y2tQ5t!vz+!#3yH!vh0!v[>5=Q5n!#3y8eO1Q!u~$!uB$!tk%Q!tk0!#3y+DQ5s!#3y~!#3yG_f^O4f[!#3y2fQ5jf3!$Ov$!#4$%Sf@!#xV%O3!}]&dO1f4!#Q1$D!}H%:Q4uO1S5uQ32Q5u!$;a&5u!sX&eO1f5!#9f$EO1O4!#YM'u!sM0g!%Cf$Q4yfG!sM,!#30/f1!~^ML!~^3K!~^IlfJ!~^+l!}#+v!{M2<f;O2S5w!~d/f!~dQK!tf&J!~dRk!tc+x!~d5I!~d&yQ1d!sP$!{/%!s0$G!$W&$!~d'e!~d&k!~d@z!{X7k!~d+!sc$S5{!v=2;!#Ij$|Q4yfK!~d2!s;'Q5z!~d,}!~d4e!~dD~!~d$60!~d261Q6!|}'J!~dJ!vh0!v[>5=Q5z!~d9kO1Q!u~$!uB$!tk%Q!tk0!~d,JQ60!~d~!~dIefdO4fa!vc%!#?@OZ!#?@+jO1O2fPfk!#?@/mflfkfg!#WW163!#WW&V3Hlk!s3$!}f$u!~48!~y-iO1f9f8Q4yfI!#3z$IQ4u!#~M$!#3%&!~v81!~v5M!~v3L!~vImfK!~v+m!}9'64!{_2=f<O2S65!~v/g!~vQL!#4^'!~vK5v!~g5J!~g%66Q1dfl!{2+!s0$GfJ!~g/f!~g&l!~g?67!{[7l!~g+!sc$S68!v-0wQ4yfL!~^2!s;'Q67!~^+6!#c<4f!~^C6!#Ya$6!#c726<Q6<!#8BM!v_4!vR>5=Q67!~^9lO1Q!uu$!uB$!tk%Q6!#c/8KQ6;!~^m!~IEgffO4fc!#>/&!~FK\!~F,l!~F$Rfm!#bz+6=Q1Yfofnfmfi!$<|3!#JU&!#=2'O!}B+!~?6mO1f=f<Q4yfM!~?,!u<$!~31!#tT$!#Jc0!~>%2!|M&O!~>3N!~>IofM!~>+o!~>+>!~>2?f>O2S6?!~>$S6@f2!~A$i!~AQN!ti&M!#>9Qn!tf+A!~P5L!~P&BQ1d!sP$!z|%!s0$G!}#$!~P+h!~P&n!~P@C!{M7n!~P+!sc$S6D!v@2>f=O2S6EQ4y!%RP$!~Y,!s;+Q6CO3f1!~Y%F!~Y4h!~YDG!~Y%H!~Y3IQ6I!vz+!vwH!vh1!v[>5=Q6C!~Y9nO1Q!u~$!uB$!tk%Q!tk0!~Y,MQ6H!~YX!~EFkfj!#9e&!~EO`!~E,pO1O2S6JfVfqO5O2S6K!#=k'sfrfqfm!~H=!s+$6f0!~C;nO1f>f=!y/'!~C=!ua$Ef!$$d$!~K/!~@e2Q!~1-6@!#=8%!}uL!wJElfkO4fh!u,&4l!u0$OQ1P!#Jk$!$%s/Q4mf0fPfOfNfM!$%n1!vT+rO1fBfAQ4yf1!vTG5O2f4!vT62!vT3R!vTIsfQf6!#4-%s!#4-'L!~T2CfBO2S6M!#A-$5!vt$m!vtmpfoO4fl!~T%N!{COe!{C,uO1O2f[fv!#F&/xfwfvfr!#F&2O!{@44fP!x;,k!x;7g02;@S6!x?&fL!xA;qO1fAf@Q4yQ6P!xBG4O2!%o[$S6QO!$<dOofnO4fk!sb%R!$4?46N!$3i,6O!$;136S!s/$V!$2j$!uvFlS6T!uvOT!uv$!uM$!t:S<XS6U!t:OU!t:]=DS6V!t:OV!t:,!#@7%!}'$Q!}'IrfPf5!}'&r!}'+W!}'2BfAO2S6X!}'%4!}'$l!}'8Q!xj$1J!u_,o!u_7Q6Vf0fRfQfP!$7,5!u7$!$nmIufSf8!u7&u!u7+Y!u72EfDO2S6Z!u7%7!u7$o!zj%[!u:5!{TErfqO4fn!sh%\!#3,Ng!#3,+wO1O2f]fx!#3,/zfyfxft!#3,2]!#3,,4fR!v~,n!v~:g02>0S6^!%lf$!w+6!v|GtfRf7!v|&t!v|+_!v|2DfCO2S6`!v|%6!v|$!v:$!vhFqfp!#7h&S6aO!$nGHp!#@D-!$nG/6[Q6\!$lj2ofn!t#0BO!%i#727!uL0GfFO2S6b!#HP%cf9O3S6d!tI<!voHvfTf9!vo&v!vo+e!vo2FfEO2S6f!tI&gf8O3S6hO4fp!vuJsfr!{I,i!$mg26hfr!v0,!%4i>x!tr+j!#J#4V!$mJ'x!#FG'!s0$GfVO1f;!#FA6!sF$JfxO!$m2cwfUf:!tu&w!tu+kO4S6lQ6dO4fq!vKJtfs!vy'S6m!$l^,6lft!|?&>Q1yfxfVf;Q6jO4fu!$l]-yfWf<!tY&y!tY+nO!$l62!xR/JfIO2S6o!xR&pf<O3S6qfv!t?&!zz&uftO3S6r!#3hLm!#3h+}O1O2fcf~!#3h-p+01Ap+01@f~!$lRP!u5/IfHO2S6s!~R%;O3!v0+!yz'q!ws,!$j?'}f~!$lc2v!s_$!uTLn!uT,~!uT$d!uA$!uW3B!u\,Q1yf~f\fA!wg&~!wg+t!$lKO|f}Q6qO4Q6rg02>PS6uf~!t0%!v1%LfKO2S6v!x@&wf>f1O5Q1_g02@KS6!$hU'!s\&6wO4!t--!s<%f>!zs%_Q!sV+!s>$!uF$!t7&MfLO2S6y!t7&z!sm/!sS,f?O4!vvMo!vv+!vn%1O2fe!sn$!#Z#,{!v|&C!w%,Q1y!u-%]fB!w#%!sf&!w&&|!w&3f0!uP1!sm$C!uP&OfNO2S6}!uP&~!uP3!tG$DfBO4g02B7S70!s7$p+01EQ1b!sv$!$R:$Q5!~X%EfDO2fCf?f0fhf1O<!v$&4UQ52Q52O3S7!$Tr$:!zQ$<O1S72O1S73g02D3S74!vI+a!t6$!t@$!t;,O3Q5_!tO%5jfQfPO2S7!#}M%4Q1IQ72g02ESS76Q52Q3L!sR$f!%Oe%O3!x[%!tR%73Q!t=3F!uR/C!t=-FQ5jfRfQO2S77O2S78!t@-Q!t;/FfE!t;'!x~Mt!x~0E!x~$j!st$!|y3!sG$G!ta%!x{%EfbfG!x{,E!x{&!xx6!um<I!t$$!um&F!um-IQ5jfUfTO2O2S79!uj;IfH!uj+2!$<~$!se$JQ5jfVfU!$+d$9!tL:K!sQ%!tL%HO1O3f0!t8;KfJO2S7:O2S7;O!$k6'!$?<'vfcO!$-'&b!u+%<fR!#9Y$!tI6J!u[%!tI%G!uo$7<!tJ;JfI!u\,`!xHJx!xH0!$r3$7=fn!sw$!xK3L!v,/!xK$IfffK!xK,I!xK+S7>!$z/Ce!$z/$wQ2efwfeQ7:O3S7!%\03j!tq0H!tq%@!#3X$7Afm!tG%5S7B!$yeCwQ7@!sW+O2S7C!$yk%7B!{w%Y!uX,!wA&!u]$HfefJ!u],H!#5#&7DO4S7EQ7BO5g02F[S7F!t8$!#7m&!t?-p+01C!$4l$Q7;Q7:p!#<d%Cf0g02H?Q7:O1OA!$yuIf!$yu$xQ2efxff!xr&LfKO!%]K5jQ7!$}q$!xG+!v1+!$yp,7!$JM$!z9%!xZ%Q1b!s=$S7GO3!sa&O!$w}%!sL$Q1d!sG$!$%m$e!s:%7GO!$z#:e!#gU$7HfwQ!xY3S7I!$z#47IQ!xS-!s=/!u-,!&?O$7J!}g3!s@$S7KO3S7!~g%!u41K!u4$EO1Q7I!u5+KQ7K!}P%M!$z94!t\&O4!s80JQ7LO4!xT+I!$z?4!s^$O3!s\1O3fmQ7L!$z?47IO2S7NQ7NQ7AQ7J!$z?%7N!$u%&p!zC-!vN$9!sO%!$w5-7L!$w5+!ur%!$w8'!ur&!#I8+7HQ1d!s{'2F!s3/GfeO1fJ!yj4!vP0!#5r+2Q38!vy'!s:&!~:&fJfo!$Is%7:O2O8fnO4Q7M!%rw,W5HreadpB212W!yS$Wi2X2_!$lu$X!$<y$n201!tX$101!$uF&i2Y1y!s]$Yi2Z4Hsc!#F/$Zi2[4Hfit!s4$[!sg+0!sg3!sb$!#Cl$!$xE&vf0fn!$xE'v!%J'V!wa$!#TF?Q1K!#TA:3pQ6!$t_5!#R/%!#^y%]!#^y2!tG%n0112E01!#lr$f!$k,%!sF+!#\n%i2\1m!sQ$\01!#ls+fK!$oO$!sW/i2]4scs!vt%]!s+$Qf0O!$%n8lO1f<f;!#|t&!#bF=3o!#Tv%O!#g`4M!#[A%L!#t\K64!#QL4K!#3v%OQ1dfm!#QO'!s0$G!%N7$A!#tM%g!#tM%m!#tM>7!%_c7m!#tM'!sc$S7Q!#Tr-65!#yX&!#tD-!s;'Q7P!#tD'7RO!#tD2g!#tDB7!%?A$7T!#tD17UQ7U!vb+!v_V!vR>5=Q7P!#tD8mO1Q!uu$!uB$!tk%Q!tk0!#tD+LQ7T!#tDE!#TcEjfi!$:i&O3Q6C!v`+!xM,0!xM&p!xM>!sQ$!zB-Q!tw&P!#{xQq!#>_'V!zQ5O!zQ&WQ1d!sP$!v}%!s0$GfOO!${'&!vw2q!yz+!%kn$7X!#[n1Af@O2S7YQ4y!%}}$!z',!s;+f0O3f5!z&%Z!z&41!z&D[!z&%\!z&3]Q7]!vJ+!vGH!v81!v'=Q5=!%/A$!v09!u|$!uA$!tj%Q!tj0!z%,PQ7\!z%infmO4fj!#4`&!#C&$!sB'!~S-XQ4y!&#d$S7^!~V-!s>'!zX,2!zX&r!#4#?_O3f6O3!%/#'>fo!}j$W!yx5P!yx$Q1dfr!vp+!s0$GfPO!$+<$EfRQ7_Q7_!sd$EfQ!~2$_O1Q7_i2^6signed!v?$^!#>2+_!#vE3!zi31!#y3%!zi&!uI$O4O3!#}J&i2_2rvpB212_fi!uo&oO1O1!}23P!x$&O!}2Rp!}2+`!v85N!}2&aQ1d!sP$!v;%!s0$GfN!}2;p!uG+p!}2%b!}22@f?O2S7cQ4y!&1F$S7d!}5-!s>'!}5$4!}5%e!%U2%E!v?$2S7f!|c3gQ7g!u{+!|cI!ui0!u\=!|c>pO1Q!uU$!to3Q!to0!|h,OQ7f!|himfl!$%L&!$$S1mO!$$S8!&\t$N!#up:sO1fCfB!$$SE!#?o&7!#?o52!u_&S!#?oL_!z85R!z8&hQ1dft!wZ+!s0$GfR!&cC$!wU5t!z8+t!z8%i!#?@/`Q4yf2!#?@1!s;'f4O3f8!z+%j!z+3k!z+3lQ7l!u`+!u]V!uP=Q5=f4!z+9tO1Q!uI$!to3Q!to0!z+,SQ7k!z+G!#sD$!#7C/q!vV-ZQ4yf3!vV2!s;'!#4D%u!w7%mO3f9!#6v/r!us$Y!xR5S!xR&nQ1dfu!v$+!s0$GfS!#6y'3Q7mQ7m!#6y%TQ5=Q7mO1Q7m!#6o2m!#6oC!ve$u!y<+!u'&o!#6r-!$+|/Q!|d,!$297Q6P!$2:L!$+wC!|f'6!z3%pO!#}m0R!|aML!w55Q!w5&qQ1dfs!w5+!s0$GfQO1f3!vK7s!vK+s!vK%rO4S7s!y4-M!uQ+!y5/!s<+f3O3f7!y%$!zr0!|`1Q!$2P$!$%3,p!w6;0fSfRfQ!$%3<!vDLe!vD5T!vD&tQ1dfv!vD+!s0$GfT!wc$!vD6v!vD+v!vD%uO4S7v!vD-f!vD8!s<+f6O3f:!vDEi!}_4!wQ/b!t3,S7w!t6-!s?+!}d&w!tt%xO3f;!}d0t!v7$k!v75U!v7&yQ1dfw!v7+!s0$GfUO1Q7x!v87w!v8+!tB&zO4O3S7{O2S7|!$&x/S!xk,!$-x9PQ6^!$-y:3pQ6\O3S7}!#U[3if0O6S7~!#U^%7|!#U^8!tMF1K!$0H;!z0H!#5]/!#5P<f5!#4f:7oO4S80!#7C1!yo5!s<+f5!#78'!#9%0!$0J$!$+`D!s['!$'C:S8!$35F!{r3}Q4~!{r5!s<%!{r;!x7&!{c'!zZ$!#N@%oO3S82!$,~SHfGO2S83!t^7!s<,f8O3f<O3O3S84!$-B]!|h4!|[=f7!|Z;7zO4S85!~S1!vl6!s<+f7!~C'S86!vo3m!$-]286fsO!$-]A6n!~}5W!~}%87Q1dfy!uH+!s0$GfWO1f9!uH7y!~|+y!~|$88O4S89!z&=:!w-J!$0A8!tq$;Q!$0D:8!tq7x!tq+x!tq%<O4S8=Q84!vk2!#I%Duft!$0%&S8>!$/S,8=fuO3S8?!s6'9fvO3S8@!$/N%!#Nm'zO!#Nm%8!$Us5X!uW&BQ1d!sP$!uW%!s0$GfXO1f!&Ud7z!uW+z!uW%CO4S8D!u/$!$-?8!#w^$8E!z7,S8F!|H-!s?+f;O3f?!z:%GfwO3!}r7!up$H!#:t1y!{G-y!#587y!#:q1}!u3%IO3fA!t@%J!#:t'2!v`,}!v`+K!v`5[!v`&LQ1d!sP$!v`%!s0$Gf[O1Q8!&uj7}!va+!tT&MO4S8NO3S8O!$28K6o!vn/P!ua-!s?+f:O3f>O3O3fv!$2Q08G!s1+!$/=30O4S8Q!wA7!y{$R!wA22!xZ0NfMO2S8S!wJ7!s<,!wJ&!%O-$8TO3fB!#?=-!}I$t!w65\!w6&UQ1df~!w6+!s0$Gf\O1f>!w57~!w5+!t?&VO4!t15!s|=Q8T!s};8VO4O3S8W!$4@A}f~Q8GO4Q8H!#w+&!x>4y!#7?7!s<+f=!zi'Q!zi,Q2>Q!zX1!zK=f=!zJ;8MO4Q!z>%XQ32!y<,JO2!s6$>Q8NO2S8Y!%kD1wf0fo!#q}'w!#q}Vn0!#p\F!#BJ+!#Mn9T!#MnN!$Po$!#MGZ!#L<5T!#L<7T!#L<sT!#L<i!#K15T!#K17T!#K1p!t3$S8Z!#?_0!s?%Q!#J}/7{O2S8[!#IgQT!#Ig77}Q!#IC'8[!#ICYT!#IC_!#HQ5T!#HQ7T!#HQP!#GsV50!xW250!#GiB!#GRR83!t42!s7$!#G?-\!#G?]!#FM1!uF2bQ50!#FC-]!#FCD]!#FC0!#DdG8=Q8\!t%2!#C'%8?Q!#Bi'!#AO<8E!u0$S8!#n~,!s:$!#A<-_fwO3Q!#@}ET!#@}7T!#?i%!#@q&`O3Q!#?IP!tq%a!t$-oQ50!#??=_!s1,QQ!#>k>!#>L%T!#>b7T!#<d%!#>V'!#<PH_!#<PB!yB2yQ50!#<F-!v>$!#;I0`O2Q!#;>~!#;>aU!#;>NU!#;>:1!#a\T!#aO<Q5=f3!#h`8sO1Q7r!#k'/M!th+!#</4U!#</-S8b!#MXRQ7sQ!s\3!#io1!#<hJU!#<hD1!#a{T!#an<Q5=f6!vc9vO1Q7uO4S8c!vf-f!vf8!s<+!#80+S8d!vfUvQ!s\3!vf3!#>=F!tl$S8e!#7T/!s?&Q!#b<H!#b/=1J!#~-$5=Q7x!sw$!#l_0!#Xq>!#l>1!#?RFU!#b;=1!#`lnQ5=f!%o39!#`q&!w0-Z!xv8!s<+!#?C+S8f!#?Fi!zF25!zA35!z<0g!#?Il!#_g25!#_b/h!#[]<i!whJ!z9K5=f!%7i9!yw'!{r0!v@2bQ5!#_]/j!#@@DjfsO3S8k!#_`N!#_S<Q5=f9!u69yO1Q!#_L$l!#cQa!#_I/!#_<<Q5=f8!tZ9xO1Q!#_5$mQ8h!#BZ81!#^O$m!$c1$!s3%l!#@3'!#S6$!#^J/!#^=<Q5=f:!tX9zO1Q8CO4!#Cb>1O2S8n!z^-EQ5!#]x/ofwO3S8p!#CeFU!#Ce7U!#Ce1qO3S8!&,d$!#][%!#UrJQ5=Q8I!uc9!#Ux&S8s!#5}%!#DjJ!uy$t!u,-oQ5!#]'1S8u!#Dm/o!s1,!#DmGU!#Dm7U!#Dm1S8v!x{&!#[=N5=!'p{$!#[A<!suRQ8T!svA!v~0!#Fd;oO4S8w!#FgA!yF35!#\//!y@$x!v2,!y>Nf=!y=AQ8sO3!#Gi/qO2S8y!#\7&sO2!#Gtt!#=DE!#Tma!#;tk7vQ!#;JK!#:GG85Q!#9%:!#8o-!#R4Kh!#R4J!#4i'8r!#Pd:!~<E8v!#OB:!{I+8xQ8XQ8y!#NF~!#NFbV!#NFNV!#NF\!#b[5V!#MR7V!#b[<!%2%5!#LtIV!#Ltf!#b[5V!#K}7V!#}r=!u95!#KGF!t6$S8z!#B[/!s?&!#b^6{!#J2QV!#J2_!#a[5V!#I>7V!#a[~6g!wO052!#aSv2!#I022!#I0-|!#aSf6c!xT052!#H1-}!#H1D}!#aKY|!#6=J1!#Dg92O2S8~!v=-EQ52!#Dg,90!#aKJV!#Dd7VO!#Dd/91!#aKM6p!su-oQ52!#a@<90!v5,!#CQGV!#CQ7!t|$!#a@S90!#a@<6!~]/yQ52!#AO,!v'%!#a8/91!#a8y!#3TE!#@B6!#o4/{!$h1^!sL$!$h+0Lf4!$h+-212_!$\r0!$U^1T!#8F%!$N=Z!$N0=!#ZN7!$KY'!{Q,`Q4y!'ZA$S9!{S/!s>'f0!$N#'93O4f!}L$S94!#tn0S95Q95!uD+!uAp!$U#=!uF+!ti,Q!ti0!$Ms-94!$MsK!$TN-q!yt7f0fUfTfSfR!#@?:wO1fGfF!$TNM;!#;6/!$TN0W!y7M!#V#I!$TA8!#Uz&!#9e/!$T54!s;+f4!#9m'96O4f5!y4%7!y438Q98!uA+1!#X?r4!#X?@Q!ti,Q!ti0!y4,WQ97!y4G8>!#A]3u!|[-s!$T%6!s;'f7O3f=O!#ex-v!#\UO!$Sg%f7f7!sX$EfX!#^y%f7!#f&0!s6&!$SbC!#]5&!$SV9U!{l,!$OF;T!#FP7!{m+vO1fFfEQ4!$SVL!%sK$99!#GB1V!{iM!$C=J3!#bQ>S9:!x3&!$NZ8f3!#Fn'4!%`m$!{[1Q6m!#J41t!vb;0fWfVfU!$,la!#`&M!$Ru8!#_}&S9;!{:-o!x&+!{;/!s<+f6!#@P&O4!$bA$!u}2!u/DfwfvO4fs!xe%<!|o4w!#4;,E!t[7!s<,f9!#Cm&!|q+xQ!$?3'{O!$?3%9=!vE/!$:{$Y!$:{$9>Q1d!sP$!vR%!s0$GfY!$G9:{!$:{'{O1O1S9?O4O3S9@O2S9A!#Ln/W!xx,s!xx:Q6^fVfUfT!xy5!%b:GvfuO4f!&<:$9BO3S9C!$Se+1VQ4Yi2`2e!#Ev$`Q2CQ9<f0O6S9D!#AI%9A!$1WB!u2<1K!u2;!}lI!#5]I!$St8!#k/'9E!#761!zz5!s<+f5!#78'4!$`U$Q9BO!%YPH8!#M{9`S9F!ugF!|q+!$Di9!|d4!wp&!|#'EO1f7f!zp$G!#PNP6v!$@w7!s<+f8O3f@!#=i$H!u[;!xAI!|v1!|i>7!|i;9?O4S9I!vJ'!$K}87!#OB+JO4f8!vM$!|;ExfwO4ft!|;%K!#Qw29J!$Lp$!#s#>!$D%K9!#m/?9L!yb=!%{zI!#57$|!#57'N!#574Z!#57%OQ1d!sP$!tt%!s0$GfZ!$SW:|!#57'|!#57$PO4S9QQ9HO4f9!w1JyfxO4fu!w1%R!#sp,9QfyO3S9S!s6'LfzO3S9T!#sv+!#m7J!$S58!#m1&S9UQ!#V396}!{w8}!$Ru/C!yv%Vf{!#5+%!}:&=!u6%W!#:R1}!t,,75!#436!s<,f?O3fE!t,%X!#:U'!$Rb+p!%SD$!xG&!$qP5_!xG&Z!%?=%B!v;'!s3+Gf_!t6%!v>4!sI'!xP$!s3&O1S9[O4S9\O3S9]!#taK8S!vf7!s<,f:!#W,&fz!#X:1!#4k,!%Wk50O4S9^!w</>!y<%_!#Xc<77!w<8!s<+f@O3fF!#>h-!w70C!w7+!%&G5`!w7&a!w&&C!w7/!s3$Gf`!$Rl9!sI'!w7+C!w7%b!#ud$!t=1!t0D@!t0>9b!#?p$c!#[6@p!%\H+9VO4Q9W!#um:75!xN7!s<,f=!{/'Q!{/,!uK$!zs0!zfD=!zf>9[O4Q!zW%d!#\T/X!$S1'9\O2S9e!#\_1{f0fs!#\_'{!#oQ~!#oQ&!$PS;!#MIM!$S1$!#LzZ!#L0'!$OY8!#L0kT!#L0i!#K>5T!#K>7T!#K>E!#JhGT!#Jh7T!#Jh1!#ID$f!#IDQT!#ID79CQ!#H;+f!#H;YT!#H;_!#GI5T!#GI7T!#GIJ!#FqQ!$L>3!#Fl;!#F[U!$K&1v!$RX&!#FQ%g!#FQ]!#E_+!$PC3!#EZ,h!#EZ'!#E+5h!#E+0!#CfG9QQ9g!#BL'!#Av%9SQ!#A\'!#@j?!v-2}!$RA&!#@`%if{O3Q!#@OET!#@O7T!#@O0jO3Q!#>qP!$WO1S!$R=&!#>g8i!s1,^Q!#>>ET!#>>7T!#>>1!#;jNi!#;jB!uG1!s7$!#;`-!v@$!#:Z0jO2Q!#:O~!#:OaU!#:ONU!#:O:1!#`Hn!$RB=!$Cx1!$L\8!#;@+S9k!#;C&!#<?H!sV,!#go1!#;sJU!#;sD!vJH!$A~N6!$A~@S9l!#39,o!x7+!#<g4U!#<g-S9m!#7V'!#8MG!sV,!vZ2!#=BGU!#=B7U!#a+<!#V}J!sL$!$Qq$f9O1f9!#jk0!#WB>!$Qo3!#>UDU!#`s=1!#^gn!$Qo=!#^l&!xd-s!xd8!s<+!#>F+S9n!#>Id!z-'!$Eu4!yt-o!#>Lf!#]|25!#]w/p!#Yp<q!wTI!y{L!$Q[<!yc'!v2'!$K|3!#?C,r!#?C>rfwO3S9s!#]Lh!$QM=!#]Q+t!#aXa!#]?/!#]2<!$QM=|O1Q!#]'$uQ9p!#A]2!~m$Q9ufy!~z'Q9t!#?='!$KWS:!$KWA!#Be=!#\L25!#\G/vf{O3S9w!#BhFU!#Bh7U!#Bh0xO3S9y!#5e%2!#T5TQ5=f?!ud8!#T:-S9z!$QKM8S!$[{2S!$QH&!#Cu'S9{!#Cx/v!s1,!#CxGU!#Cx7U!#Cx0S9|!x{&!#YjS!$QM<!#Yo-!s~Y@!s~D!$QXB!#F$-vO4S9}!#F'A!y`35!#Ze/!y[$~!vI-!yYT=!yYDQ9z!$Qg09xO2S:0!#Zm&z!$Qg3!#GAe!#=<E!#Sha!#;lf;Q!#;JE!#:GG9IQ!#914!#8w-!#Q?Kp!#Q?D!#4t'9y!#Os:!~CE9|!#NU:!{:+9~Q9dQ:0!#MS~!#MSbV!#MSNV!#MS\!#`y+!$Mt7!#`y4!$O%5!#L/IV!#L/f!#`y5V!#K87V!#{S7!u34!#J`GV!#J`7V!#`|6:1!#IMQV!#IM_!#_y5V!#HY7V!#_yx!$Jw4!#_yh6!$5Q-v!$Pv&!#HK$:2!#_qg!$Ni3!#GT+:3!#GT=:3!#_qX:2!#_qU6!tt-6}!$P_&!#D&$:4!#_iJV!#D#7V!#D#/:5!#_iT2!#Br22!#_i<:4!v',!#BoGV!#Bo7V!#_i\:4!#_iC2!#@d22!#@d,!v@%!#_i/:5!#_iy!#3=E!#?N6!#m;-:1!$PsqPf8!$Ps2!s2$O!s+$8!&=_%!}Q$6!t,%21!&&G$f1O1!x^2k!w?,6?Q4yfO!#4e1!s;'f0O3f!xZ$O3S:!#NW%flQ2>Q6>!#E+-!#|R$M!&','o!#NI'!s0$GfMO!$FI&Of0f!&G%$EfN!$OM%f0!$FI10!$FI6S:7!#O+4o!$-i'oO1O1S:!$FX%eQ1_Q!u%HD!u%,!t/;!s{'!vf2!#X_&!&%Q81!&%Q&!#]w'mQ!&$aN!vM%Pf1f!#^'&OQ5=f!&/y$!vM11!vM7!uA5!&%A&O!&X8Mb!&b0+rO1O2fXfs!&qH/uftfsfo!&Wc3!vF-!#Xj&!&2U7f3!&1~-j!~z56MQ4y!,5E$!se-!s;'f4!%:K':9!sc+1!$Yf~!$Yf+!$?|7!$Yf1!$YW85!$YW'::!&9m3n!$d;&!&9m::;O4O2S:<!#|,0S:=Q:=!ue+!ubp!#bw=!ug+!uA$!tj%Q!tj0!$Z0-:<!&0'hqf0!&uq&O3!$cQ,wfxf1O!#7k$>fs!uZ$!%>?J!}%%V!$Ss,U!$Ssa!%>w':>!}+Oh!}+,x!}+$^fy!}+0{fzfyfu!&kg>1!#9L&<!{u0S!wP&!&$9Z!&$+=!$\L7!%EV':!'J;4m!{OD?!{O%@!{O3AQ:A!u?+!u<pQ!$\J<!uA1!tj%Q!tj0!{O,RQ:@!{Oip!t=$!',$$!{P0vfw!}%%!{Q%!&1<5!&1/CUf6f6!{Q&T!#s{%f6!{Q26!{QI!%AO&!#7m%>Q:>!#G}&!z:'!&By$!$Zuw!$FF7!%>H74y!,A5%:B!#7@,!s>'f8!#S{$S:CO3S:D!zr4q!zrD!,sf$:!++j2:GQ:!++j&!#|Iu8!#|IA!uA$!tj%Q:!+,^8VQ:F!zri0!t=$!&~s$!#5NNi!#5N+yO1O2f_fz!#5N/|f{fzf2!'F<8!#MF'!z-'!#X'&U!&37Y!&3&=7!#8<>!z--fQ4yf!%'26!+zW%!%Hr&:H!z$4p!z$D!,sM$:J!z$3KQ:!'he&U!unq!#uh=!us+!uA$!tj%Q!tj0!z$,UQ:J!z$hQ:>!t>$!'1C$O3Q6ufyfzQ:BQ:Cf2O5Q!&~j-!sA&O!'#?-!s9$C!t{$!sQ0zf{Q!$oq'!,O8$!s]/!sE$!x?'!sK+f9!$p%%!'#BM!+mL,z!{Z$`f{!{Z0}f|f{Q!$+lN!#8'$Zf;f;!#8'%YQ5=f;O1f;!#8'1;!#8'H!$,L&!'$<<f|f}!#aO'!+]q$!vO0}f!#[;04yf[O1f<!#[?%4Q!'+_+!#\f$4yf\!$J8$S:L!-1T$!wh1!sT&:LO!'+W5@!x@4p!'+W+5!%'_%f]!$Np$O!'+Q8A!x52!''h72>Q6!+~05]!#Rj&p!''w%!#pz'!s3$Gf]!wn+_f@f@!wn&^!#sY%f@!wn2@!wnH!t-'!$Px'@O1O1!',;I!#]}$4y!+k`%!v44!$TH%D!v4%72Q7!#Ro&!&}@-p+01EQ78Q4yfb!$r[&72f0O2S:M!#Rj%Mg02IjS:Nf0O1g02JgS:OQ18!'&r'C!'+,&i2a2b!,qS$a!|bMs!&{i/D!|e$i!th$!&}Y2!'&y$!u'%!$Uc-DO!&sT&!xH3a!xH/D!xH/!s3$Gfa!xH+cfDfD!xH&bQ5=fDO1fD!xH2D!xHLD!xH/D!xH81!w[=G!''k%HQ5jfTfSO2O2Q4yfd!wk$!wa,Q!w\%Q!wW/H!'/K%!#XR+!t+3HQ79Q4yfe!xa-1O2S:P!s~/1!s~2IfF!'0I@7C!ws/!'#o-2>Q7D!#:S/!&wZA!wZ&gfHfH!wZ&fQ5=fHO1fH!wZ2H!wZLH!wZ/H!||:!vN6J!wT&KQ5jfWfV!wT'g!v^-3!#nM'!v[$4!v[2L!'-^%3Q!'7O$!s;$M!tf&J!+k0$Q4yfi!$|V,MfLf8fpf>O<!$|z$p-0!sC'!wA&4UQ4yfjO1Q5!tM&!'0W5N!t:/KO1O3S:Q!uI&NQ5jfZfYO2O2S:R!st&O!'0q6Nf0O!'7P,!t98M!uR$!uM,!'4['MQ5jfYfX!t6%S!ua&O4!w/1LQ!sA-O3i2b1r!#B,$b00!'em&0Q2OQ19Q:R!'4e<O!uR%!tV%LO!'4e$4yfk!tB5N!s@-!'4a3zfgO!'4a&f!u2%TfV!'4a5:QQ:T!v\,!t00M!sA/!'7+1OQ5jf[fZO!'7+8!sI$!to%l!z'-8O2S:U!t|+3!t|&{fh!t|+g!t|%VfW!t|5!v;%:V!v0,!s}%7!{&%j!tQ5!t/&|fi!t/+h!t/%W!tj,7!z?&f0!sv&9O!'8S&7f0!wj4P!t$%!wj%M!yB$!st-!#sT&!tY/fr!sH/Q:UO3S:XeQ:Xg02KQ!sL'sQ4y!&x?$!u'$}fj!u'+iO2O2f9!$wO&4Ug02M8S:YQ1<!,/f$!s`$!%8p0p!|E%Q!#mt3f0fn!+&W$!$#c9p+01QO1f`f_Q!%8vLT!so%g02MXS:Zp+01UQ5jfaf`O2S:[Q!%7V%!#{D&!#MV$!$#A$Vfq!#MVK!#<-'!-:K':\!#<14p!$jk$:]!#7K%S!#7X-!,`0%pO1fS!#6s9S!#6s-S!#lf$^!&n@1bfaO2S:!vC$!%6\1!s;+fSO3fV!#N>$`O!#N>1!|u%!#NAB!+0G$:b!#NA2cQ:c!v\+!vYH!vG1!v:CQ5=fS!$6f;SO1Q!v0$!uM$!ts%Q!ts0!#NJ+qQ:b!#NJh!u;U!%:<&S!#bu%Efq!uO&fS!#=%1S!#=%K!us0p+01L!|T,!~Y0y!~+%p+01Dfp!~/+o!#<z&4!#4v,?!sh'4UQ!~9%@!sK%5!|D%!#EpIp+01G!#Es/!#\z%df|p+01!-5^$:e!#A+-!}d$!s0$X!|q0!--@':f!|q5t!|q&g!w;&W!wH/!,[i%t!wH+7fW!#`'%EfuQ5=fWO1fW!wH2W!wHLW!}V/W!}V%h!#AN2i2c4HlenpB112ci2d4Hrd!s4%d!$1>,!&?6$!%?D&n!#6@/J!#6@6Q6P!+9p%j!#6A=P!+G#$Q4!%?JL!sp$S:iO3Q!#6@$TQ5jf`f_O2S:j!sp+!$5n0p!#69T!-FJ':!&e{5o!xF&l!x9&R!xF/!s3$GfoO1fR!wa:R!wa/R!wa%mO4S:!''1,:[!uC+!#64-!s<+fRO3fUO3O3O4S:o!#654L!#65CpO!%>3H:op+01K!}w:x!}w,Cfo!}w+n!#?,$q!xK172f>O2S:r!}~2?O2S:s!x,/J!y{0Q!y{;0!+&&$!$uVa2>Q!}v1!}iCfW!xI3S:t!}/-:hO4S:u!#;S/ffeO2S:v!xF8!s<+fWO3fZ!xF'w!xF5Q!xFDx!xFKw!};%!#gFPp!'PQ$!#6<,YO1O2!#[:$Z!#U1'S:y!#69%\p+01[!sD$!|q0!-IX':z!|q5v!|q&{!wA&Y!wN/!s3$Gfv!,UF$!|q8Y!|q/Y!|q%!'`73S:}!$?S/s!z20P!z2:Q6^frfqfp!z35!#3mSV!uz+~!uz5s!uz%;0!um&V!uz/!s3$GfsO1fV!uz:V!uz/V!uz$;1O4S;2!zV0efdO2S;3!zV7!s<,fVO3fY!zV&;4p+01!,g5$;5!,6ZUQ!|&/:!%@g7!s<,!{y/p!zp'f!'JO+:}f0O2S;6!$8U=!x?@1K!x?;!u?7;!#Ez5P!}KC;!$CQ$!vK$1AQ1!#~N$!#[-7[fXO2S;8!#6l7~!#6l+Ifu!#6l't!#Ae%!#6i&!#[8&!#6_'!sE/!~JQL!~J0\O1O2p!#c6&]!#`X2_p+01^!sA$!{N0!,`o&!{K5y!#`X-\!{H/!s3$GfyO1f\!{H:\!{H/\!#[?6S;!+yR$!-U~$di2e3Hb!-l9$efB!wK+!x,$<O1S;:!wT2ZfWO2S;;!wT8}!wT,Hft!wT+s!wT2!#Yj$;:!#F=2!s9$!w]-2OQ4UQ4~!s+$!,LE$Q4XQ4!#C{$B!us%!u}$!uU$8Q2C!|2+!{u,;9!$@F1!,>X$!-Ir$eQ1<Q72!zB2!}+$<f2f0O3!uv2_f\!#aT&!#Vk4C!uv,Mfy!uv+x!uv8!t2%!'O|$!v#3!sB%4f!#\r$!zgYP!zg0!,f;$;<p!#h%&a!zj3cp+0!y]%a!zj0`!zj<}!#77%=!z`&`!zm/!s3$Gf}O1f`!zm:`!zm/`!zm%S;!'gz/S;?!#|:%c!#HT,e!$<z%!wr-1Q;:!ws4^f[!ws=B!ws,Lfx!ws+w!ws>!zs$!wt;3!sC&!{#1!tr/4!tr'!+tV%Mf0!t}0bf_O2S;@O2S;A!#\@%Af2!sJ$;f4O2S;Bg02OCf4O!$PS&MQ;B!sk0af^O!'m6-;!'h%8|Q2D!'fl$OQ2e!s-$f|!yH&!t>%5O2S;CO2S;DO3S;E!x12!'ky1!,gC$;F!#=U$;Gp!'v7&`O5S;H!'k|B!tW%;F!s]/O!,fl&;H!w9%!ze$!z`%!sI$!ze0_!ze<|!ze&I!zX&_!ze/!,\I%|O1f_!#FB3;!'rp&_!zh/_!zh'KQ;HO5g02Q6!u;%!#b$-!uB/p+01Z!$+V%5p+01Wp+01Vf9f2O?!'lzC;=p!#<A$!wm$Pf}!wm0!-;G$3!wd5;<!v-$p!~O-!#t:'!'m#,;!'m#-!~b%Q1b!s=$S;L!y9%a!'jq0cQ1d!sG$!'m#,cQ;LO!'m#4;I!v+&!yU2S;!,gv5;MQ!yO1!s@/!u#,K!z%%N!u&&!#4a%1b!s@$S;OO3S;P!sh&!u,/b!u,$KO1Q;M!u-+bQ;!,h3$;!,h35!t_,O4!s;0NQ;P!#B[$!xJ$!,h<5!sa$O3!s\1!vl%EQ;!,h?5;MO2S;RQ;RQ;GQ;!,h?&;R!'l~-!{K,FQ19!sO%!'l~-;P!'l~0`!'l~0bQ;J!us1!{E+!'lC'b!|#,p!~t&;Df_p!#[k$jQ1MQ;A!#4p&9!#3{%cf`O!,h%%f!,i@+A!,eF%!x%%;AO2Q;@g02R[!s6$@O2O4Q;Cf0O6O!tJ$FO4Q;!,e8-212e!#=J<!#8P05!#8X&!+f7$O1Q;A!#8H8F!#8H+Pf|!#8H'{!#8H=6!#>Q'1!t'$!#8Q87!#=k'2!sL%!#@[4}Q4}!#EZ%3O2O1O1!#@l/W!s10X!#@w3!s7112B!#A0>!#>lNT!#7t/d!#FU&Jp+01e!#>i2gp+01f!sA$!#7&/d!#7&:p!#<^$!#FX+d!#7&-!s3$!|v$BO1fd!#>l9d!#7&-d!#zt8!#Cn<!s+$!$^u$E!$\H9E!sG'6i2f2b!#E'$f!sS>f=!xX%!sO$!$^L85f!#5h&!t\/!sR%[!s+$!$qw2p!#az<T!#azQ!%S{$!#aS/!#aJ%T!#aJZ!#_y5T!#_y7T!#_y1;SQ!#_GK;Sp!#_G?!#_+%!uU&!#^z,s!uS/!#^pGT!#^pi!#Tn2!v66!s<+!#]i/;TQ!#]7K;Tp!#]7,!#ZKVT!#ZKb!#Xz-!#X[%T!#Xq7T!#Xq2Up!#Xq+V!#Xqe!%Ke0!s7$!#Xg?!#X]ZT!#X]RUQ!#X'&VO!+6cLp+01H!#7&/!//D$;Wf}p+01!//G,;X!#7,%!#a{$!sD$!#7,/!/&l';!%k+5u!#G4%!%/Z&X!#70-!s3$Gfu!-6U$!#7,7X!#7,-X!#_+$[O4S;\!#Nv0]!#K=7t!/'~$;^p+01G!#FQ%GftQ;;O3S;_!#FE4:d!uB&`!#t<'S;a!#Jn1:e!#JI&aO2O3S;b!#tV5:uQ;aO5S;cg02SM!#I%2GQ!#uG'p+01Rft!~x$BQ;;p!$09'f1f3f=!+7#E;!tH$H!uX&HfuQ;8!#Ht7W!uU&d!xV+!#Ht7\!#Ht,!#gc%1b!s=$S;e!#E-$Y!#Fm0[Q1d!sG$!#Ht,[Q;e!#Ht5:g!uw%!wF3S;f!#Ht5fQ!wR-!s=/!t|+:u!zz%g!u#&!zb&1b!s@$S;hO3S;i!sh&!u&/ZQ1d!sJ$Q;f!u'+ZQ;!$0S$;j!#Hq5!t\%!#Hn-fQ;gQ;i!~b%!x:$!-XA5!s^$O3!s\1O3f|Q;i!#Hk5fO2S;kQ;kQ;`Q;g!#Hk&k!#Hk-!#{B';!$/z$9!sR%!#Hn/i!#Hn0XO2S;m!#Hq-ZQ:t!us1!#pT'O2S;n!#Ht%Z!#q9+p!|P+fWf~!t&$9Q;;O2O8f}O4Q;jeO4O4S;o!--4'!#@:~!#@:%U!#@:QU!#@:;U!#@:5!#mlG!#zI0!#z<BQ5=fR!$-;;RO1Q:m!$1E-!#@v%U!#A47U!#A4-S;pO4!#A4%!#BAH!sW-!$/E2!uov1JQ1Efp!uw&fR!$&A0!v/C;p!|w%!#C5CU!#C59U!#C5MU!#C5D1!#z|t!$,S%!#[e4q!#{%2;r!#D53U!#D57U!#D5-S;sO4!#D5%!#A?H!sW-!y7X!uuQ!y7%1!$0R9!$0>=:hO4!tz$p!#|G9!#{[:!#{I0!#{<B!to&3Q5=fYO1fY!toHYO1Q!#{J4!#GzTU!#Gz=!wTI!#{2/!#z}BQ5=fV!#4V;VO1Q;1!#4V-!#H^%U!#Ht7U!#Ht-S;tO4S;u!#F>&!#F\7up!#I=&!#F[1!#El:!#EZ0!#EMBQ5=fX!uT<XO1Q!#EC$v!+V7=!#E33g02U2S;wQ;;O1S;xO3S;y!t/2!#E5/z!#E5;zO!#hX+!#E2-;rQ;zO5g02VS!#E&Y@!#E&VwQ;8O1S;{!vP4!#E#Bv!#E#8vO1S;|!#E#=v!#E#2|!#E#>!w,2S;}!#E#5}!#E#8}!t|-!/Hx$;~!#E#3;rO1S<0O3S<1p!#E#9;rO1Q;}!#B2,<0O2O2S<2!#E#5}!#E#3}Q;~Q<1!#E#A}!#E#1}Q;~O3f|Q<1!#E#5}O2S<3Q<3Q;`Q;~!#E#%<3O2Q!#Dm/~!#Dm-<1O2O8Q!#D`2;q!uT%!#DL?x!#7e&~!,{:%;xQ!,zo,;{!,z['!#Dp%xO!$Wx&Z!#;G&2g02X>!s9$fWO2O6!#E9%<2!-LD0!#SeMU!#SeQ1!#W52;tO4S<4!#4c><!$0m+!#um+]Q!#PT$;bQ;cg02Z0!w`$!#Ow[!#H,~!#H,4V!#H,QV!#H,;V!#H,W!#a>5V!#G07V!#a>1<5!#G0&!,/kG<5p!#E2FV!#E29V!#E2MV!#E2f!#a>5V!#D/7V!#a>1<6!#D/&!v6I6p!#aAaV!#@E_!#a>5V!#?H7V!#a>1<7!}`@7!}`+S<8!}c:Q!+j^0!}ag!vOI!#4X<3pQ!t}%!#c[b2!#c[22!#c[S!#3}Z!s^$!%Mx0ifQfCfGf1!%PA$2!sj$!+eN$212di2g5Hmiss!s5$g!s+'!#p}'d!+dz>!%QV'a!+f16!,fq$!sF$Zi2h3Hrb!s3$h!sy=i2i4Hsc!%Qs$i!sT$!s+%!+fQH3fsf0f2!%S,&!s+$!s@'of0f5fgO!-Ts$=!u#20!tR/j6Hshape!t$$j!%QL,3!w2-]!%[w&1!$ks$8!,46%7!tx-125!v%'7!#tG&5f0O!+du0fO1f6f5Q4yfFO1O4Q3oQ4u!#7y,!&d]Gdfc!,~%&!{'56!$DJ-63f!%Ts6V!uG2501f0f3!sP&V!s+$7!${1LU!#D$'feO1O2fKff!#iv+<9Q1Yfhfgfffb!#N|0!z6%U!th-Si2k2a!-UM$ki2l2a!y_%l!w1%i2m6a_basei2n5a_of!+Qw$9!wB'm12n!-Z4&!u=$!t'0!s+$D!w\'!-+g3XO1!/%I,4O2S<:O2!wj$q!wj13y!w?543!w?-5!&h^,S<!zW&S<<!tV%!wE29!wE$!-\o&S!wE%!u--!-XH%!s+$!-\h%!s+$!-dn$N!-WX/4l!-X<5!-\g62[US<=!-\g?<=!-\g34i!'#M1!#6|5<=!}6$4f3!s|5!$lC$1Q!-VO&Q!-XQ/6O2Q<:O2S<!-G{F2>Q2qQ!/>m%4{g02\AS<?g02]mS<@!$sf$2O1!-Xh,6O2S<AO3Q!/i,%3Q2J!s/$!#T0+!s]+!#8%&g02_YS<B!s?/2!-}Z%3O3!/5j'!-M\6S<CQ3pQ<CQ<C!zg$!$iF&00101Q3qO3Q!/82&!#>L%5!vz,O!vz7Q6P!w\%!wy6!vs4!&5X$2Q4sO2S<!-,`I!&ek$!$TJ'<E!we&Q4{Q<?Q!vx&Q6P!vy+!%m4$2S<F!vy%V!vy'V!vy5!$Sk0!vu&!s;'!vv-S<G!/97&!vy8Q4nO3Q<>!}},!-^O<7O2Q!-]h&S<H!vG'!-^H99O!/;C$!sT%I!v{2!#c:J3}Q!/58%!vU<[!-IX$S<J!vU%[!vU'[!vU$!uw$U!uw>3O3Q5!&wS-!-S<A:O2Q3u!-F~%S<K!uP'!uEZ1!uE+!u7:!xf+1!xf71!xf9!uj+4!,OSJW!#6M&!'f03<!+u{I44Q!-On$!uS,2!wr2\!-t$%<M!ua%\!ua'\!ua12!ua72!ua<V!ua%bf!&uz1VfUO3S<N!&>wOf4!tK74!|n;O!vV;!#3,N]!#3,'PQ!-Qk$!vb,3!vb2]O1f<O2S<Q!vb%]!vb']!vb13!u=73!vb<WO!#kOGfZfY!w8'S<R!%w>2!tL/!$_u1!tL%!s;+!tL-!/;w$!&@D>4FQ!/$`%!v5+5!v52_!-EF$S<S!v5%_!v5'_O!,Rb6!wkP53Q!-c/%!tM+4!tM2^O1f=O2S<T!tM%^!tM'^!#44$O!-IK&!w%F[fZ!wW'S<U!09w-!tY;!vt%Q!tK9f[!#:z%>!vi=!sg'!v[8f\O!&Ah,4:Q!/0k$!sg,6!sg+!v'%`O1f?O2S<V!su%`!su'`!v'$1!&A^7f7!yI77!yI9S<Wf]!uM&!~K&\f[O3S<X!#H@L!$CE+fdO1O2fJf!$C</fgfffe!,Tk8S<Y!%}4B!v5,!uG/6!{j:!w&'!sk&<W!#4]+!%LA'dfef0O4S<Z!uo/]f\O3S<!$F90!#JN,Q!-FV%!-F>$!w{+;!w{2eO1fDO2S<\!w{%e!w{'eO1!,TpOcfdQ<WO4Q<X!-a`/f!t7&cO1fCO2S<]O2S<^Q49O2S<_Q!-a`3T!t^%`Q4TO2S<a!-a`4S!so%bQ<^O3Q!-a[$5OQ!-a<'g!tA&d!uR%O2S<c!st&dQ<aQ<dQ5S!-`=$Q!-_b$<`Q<cf0Q4TQ4TQ!-_]$4T!-_]$!tL$TfKfCO!-_T&<_O2O2Q5_fff!u=$eQ5affQ<]Q49f9f8O5O6S<f!u%&<e!t2$b!uj$O3S<gQ6ufffgQ4|f:!y0,S<h!yH,:!yH7S<i!%W|4ffgQ<hO!%Rd-!s9$!,{V$!sQ0gfhQ4|!xs,!%TS1!sE$!tO';!zq8!%X$MW!|w,g!|w$Mfh!#R9,jQ1Yfjfifh!#;X+g!#;X'kQ1d!s5$!zx+=!zx2gO1fFO2S<l!zx%g!zx'gO!%RQ?fifjQ4|!sv,!u{2j!&%W'<Bf>!u{:6ufkflQ<Bf?!x-/m!sK'f!%WU3!sU$m!t80kfl!s{+4S<n!wt3lfmQ<Bf@!tw:lfm!se/o!%WS0!-7>+Q!-:z%!-:b$!vn+B!vn2lO1fKO2S<p!vn%l!vn'l!vnBnfoQ<B!sv,!tu2o!%cP%!tu&q!%F''fq!~H%r!~b'Jg02aGS<s!sa'qf0!s{+4Q6^!%Eu'!%Bg&^fN!#Vr'L!~H%tf:!#<$%JQ!sp,pQ<t!sq2g02bGS<u!zu'!sD&fqfU!t+&_fO!t++M!t+%vg02d0frfqQ!&+K$O3S<wf0O7!tA4UQ<v!tA2!,VFLa!|J,q!yq%xfWfr!|M-yQ1Y!#fz$Q!,8M%!,85$!xN+G!xN2qO1fPO2S<z!xN%q!xN'q!w_%{!$#N6f`Q2jQ6J!}L&|g02ecS<}fV!vB&`fP!vB+N!vB%~Q7!#>Y+!sI$OO2S=0O2O3S=1fqO5S=2!$#^16K!$#^%=!$nD%!-3q%Q!&/Z%!&/B$!uS+F!uS2pO1!t4%3!uS%p!w`$=4Q!,3j%4S=5Q=2O5g02gE!#jr-f`Q!-5@$fk!'sW%hfgfKf0O>!$$4<faQ2jQ<x!v5%=6Q<}fW!v0&afQ!v0+!$d^$=7!v02a!wO$=8!v0%9fr!$$G8<{O1O2Q1aftfsQ1b!s7$S=:O3!xx$!#~:%ftQ1d!sA$!$$;%ftQ=:!$$8-f`!$#p+=2!xI-!t8+=5!y{$=;Q1a!yi$1b!s:$S=<O3S==fq!t>-sQ1d!sD$f`!t>%sQ=<!u_%>!$#K3f`Q<|Q=1!$#K+f`Q=;Q==O4fqfq!$#D3!sW$O3S=!si/=;O3Q=1Q==!$#F3f`O2S=@Q=@!t7$;!$#E%=@O2S=A!/K9%p!#9N&=B!#=&&|!s{$eO8!#@<%<~!#45&=Q=9Q<}!w>,!|9%S=Cf0!x7/3LftQ<zO2S=DO2S=EO3!#@:+!sz$3LfsQ=3O2S=F!t+,!yB$!y&0!$g/$Q<}Q=CQ=7Q!sq0!$%F%}!wa,!{D'GQ!|z1=FO!${L$=0fXfOO1O6Q5_fsfFO2S=Hf<!#5o%=!vi%!$&M,fqO2S=I!/P1's!|b'`O3S=J!xS&4O2S=KfX!,q+$hhS=LQ2BQ2!$vu$8g02iDS=MfsQ4wfFO!0s6$4x!s1%S=NO2S=O!sc%jnS=PQ=Ng02kJ!0jk&3O1O1!s3$7!sX%QO2S=RQ=LQ22!sS&gS=!'>r+1S=TO2Q=Q!t8$1_Q!t_1Q=MftQ4w!0s}$!tZ%!s1$S=UO2S=V!sY$PQ=U!si$S=W!sj'2!s:$!t&'!|b%!xv&2S=X!|k%f8!t>6uQ4w!0tM$!t>%!s1&S=Y!t;&!sS/vQ4wfI!sS,!,gV$=Z!t]&[!tZ'ZQ!u^3!sn1wQ4wfJ!sn,!s1$S=\!sn&]!sn'\!uJ/!vL7xQ4w!-`9$!so%!$sF$=^O2S=_!vL'^!s}&`!vL-^!vL1xQ!&+@$O2S=a!vL&0!u+3yQ4w!-Un$!t;%!-Uy$!t&%b!t#&!sV/zQ4w!,UM$!sV%!s1$S=c!tI-2n!uK6{Q4w!-KK$!s^%!s1$S=dO2S=e!uK'd!tG&f!uK-d!t$,S=gQ1ef{Q!'gJ$O2S=hO2S=iO2f5!tE$fQ=if1!s1$gQ=hf0f_!,_n&o2H!~'%oi2p2H!#7<$p!#y$Bi2q2H!#v'$q!#y-6!sR%Q=KeO4Q=>!,a-,r4Hok'pB212ri2s3Hok!s3$!%pV$X!s+$s!#xxA!#yL%i2t3Hfl!s3$t!#ySD!#s;'!&Mf&]f0fU!&Mf']!&MfU!#t#F8O2Q5B!#su/!#s5&S=j!#s8R!t5$!#m[>T!#m[:3p!#jx$!#u413q!#u4,3r!#u4,=k!tGPU!#n|C!#nfJ!#nW;UO1Q!#nIH!$GM-!#nI'!s;%!#ZQ-=l!#nIS!#m|'!#mWtU!#k8<!tw$!#mIV!#l{iU!#l{K!w@21!w@9!#l{>!#lKc!t{$!#l=G!t{22!t{<!#l=/!#l+X!t:24!zQ;m!#g?`!#ku;!v4$!#kgG!tx23!v4<!#kg$!#k9?5!sq251!#k/kU!#gD;!#jyyU!#iF;Q=m!#jk'!#j=G5!#j8]5!#j3]51Q!#ixR!x017!x04S=nf]O3Q!#hLG!ss16!x}5!#hB1=n!s1+<ZQ!#gwU51Q!#gdg=n!#gd$<fQ!#dP151O2S=o!uL,:!uL2S=p!#dF8=o!#dF3=p!#dF=5!#dAA!vk2!#d<0!#cY1!#cJ751Q!#c7\5!#c2A!tl4!#c,-!vc%q!#c$@=qO4Q!#bh=!tP&!#bKU51Q!#b8\!tE'!#as&!#aj,Q!#ae05!#a`3!#aH>!sT+Q!#a>+5!#a9$<vQ!#`g>5!#`b7!#_|F51Q!#_i9=r!#_i9<|Q<}fV!#UE%51Q!#_3&s!#_3$t!#_3;t!#_3H51Q!#^x1u!#^x,vQ=tO5g02lG!#^sC=!#^s?!#^h&!#XL$51Q!#^B&w!#^B:=rO1!#^B/=rO1S=x!#^B6=r!#^B/xO!#^B:t!#^B7v!#O>$y!#^B-vO1S=zO3S={!#^B5v!#^B/!1$p$=|!#^B:s!#^B0yQ={!#^B2!#^30yO3Q=sQ={!#^3+!#^#+yQ=AQ!#]e/y!#]e;w!#\I$!#]U$51Q!#]F$}!#]F3!#]<95!#]74}!#]76!#]#'5!#\z8!#\q0sQ={!u$%!#\g&!#\W'uO2S=~fXQ1_Q=O!s+$!#[L+Q=SQ51O1S>0!#Xb0!#Zm$!#Zb0!sJ+Q!#ZT-!#Z&$!#YU,!sq3!#Y$,!sh,1_Q!#XS%!#XH0!t2-!#X:,!#Wh&=c!sG-2nQ!#Vq%!#Vf0!sH+S>1Q=hO2S>2!#VX,>2!#VX$!sC$!#VX+!wF$o!s+$p!#Ux<!sF$!#SX$!#VF?~eO4Q=|!%J10r!#V7Z!s+$!#V0~!#V0H!#UTuV!#T3~!#T3$V!#T3KV!#T36V!#L`3>3!#T3~!#T3RV!#RH<>3!#T3~!#T3DV!#T3KV!#T36V!#T3~!#T33V!#T3KV!#T36V!#T3xV!#T36!zQ64!#T3yV!#T3KV!#T36V!#T3Y2!#T312!#T3kV!#T3~!#T36V!#T3<>4!#T3Q2!#T3]2!#T3]2!#T3T2!#T31!x02S>5!#T3M2!#T312!#T3@>5!s1+!#T3Y2!#T3h>5!#T3;2O2S>6!uL,:!uL2S>7!#T38>6!#T33>7!#T3>2!#T3A2!#T3b2!#T3^2!#T3A2!#T3>!vc$8!#T3@>8!#T3A2!#T3[2!#T3^2!#T3K2!#T3O2!#T352!#T3G2!#T3[2!#T3:>9!#T3H2!#T3&>:fqO5S>;!#T3:>;!#T3I2!#T31><!#T3+>=Q>;O5g02n!%uX/!$4,Z!#T812!#T8&>>!#T8:>9!#T81>9O1S>?!#T86>9!#T8->?!#T8:>;!#T86>=O1O2S>@!#T8,>=O1S>AO3S>B!#T84>=!#T8->AO!|u$C!#T89>:!#T8/>@Q>B!#T8?>@O3Q>:Q>B!#T85>@!#T82>@!#T8:>>!#T8/2!#T8$>D!#T8K2!#T82!sb0!#T852!#T8D!uO$!#T88><O2S>E!#T8>2O1S>F!#T8EF!#T8HF!#T8<F!#T8CF!#T8BF!#T8C!sH'S>G!#T8%H!#T8-H!#T8%G!#T8|>EeO4Q>C!#T8~!#T8~!#T8j!%&D5!u;$!sJ/!s+$!$wD$!0P_%!s+$N!$vZ,4_!$w<Jo]S>I!$w<?>I!$w<8!$jIF!$fq;S>!/mwF1yfTf4g030IS>Kf5!$-}%!+Gz$2S>LQ1zQ4pO1S>MO3!1W`%!#?l%!0Qt%Q!0Ua%1!$[L+NfMO3S>!#OO2!/7MJUf5Q>Kf6!t[&U!14,%>O!t[$sO1S>PO3Q!$TK$UO!$A{%>!tj1O!tj%nf1O6Q2R!#M<@2q!%LR-!%i`$7!%i`$>RQ!1:$67O1Q>Kf8Q<A!td$tO1S>SO3S>!,}z7!s\$!$z7%!wx4!/:bOVf6Q>Kf7Q<FQ1zQ<:O1S>UO3Q<EO4S>V!uy-!#Z9%q!#Mh,>VfS!#M9'1yfWf7Q>TQ2qO4fT!#Ln'1yfXf8Q>Kf9!$4~,7O2S>WQ1zQ5BO1S>XO3Q2b!#Lk$3z!xn/Tf!v$$!1H<0!0If-!/9:CS>!$b5'!yP$!#FW%TO3S>[!#LQ-!s@&!v@,!#Gg'\f]f0O4S>\!ti/U!sj%]!$[wL!&4$+f]O1O2fCf^!$RP+>^Q1Yf`f_f^Q1yf]f=Q>Kf>Q<QQ1zQ3{O1S>_O3Q<P!#MKO[!0:;%!x7$S>`Q>Y!#Ed/!vk-Q1yf\f<Q>Kf=Q<M!zL$1O1S>aO3Q44O4S>b!#ES6!%OP%!{S%;!{S&cfKQ2efKf;g0322S>df<Q4AfKf:O2S>eg032ZS>fQ3d!0|8$3S>gO3S>hO3S>i!%p,4!vZ+[!#B\$j!}c&kfAf\O5S>lQ!&>XAfKQ>j!sT%O2S>m!#F~&l!#F~&^f]f\Q1yf[f;Q>Kf<Q<J!wC$xO1S>nO3S>oQ3}O4S>pQ>lO5g033!$St0!t1'fVf<f;f:f9fSfRf8!#Fm>!v^&54fLQ2efLf<Q>df=Q4AfLf;O2S>qQ!vG+!'AF$>r!%sH65?!v2&s!0S#$!#GM7b!#GM&!z#$b!s7$S>tO3f]!#F5,_Q1d!sA$!#GM&_Q>tO!%U542tfKQ!wu3S>uQ!%U23>uQ!wr'!s:/!tg,!/em$>vQ1a!zL%b!s:$S>wO3S>x!w}$!tm'^!tm$pO1Q>u!tn%^Q>w!#G}$y!%Tx4!tJ&!#G}+!s8$vQ>xO4f\f\!%Tr4!sX$O3!sV1O3fAQ>x!%Tr4>uO2S>zQ>zQ>kQ>v!$TS%>z!%rs&f!19q'>{!#HW%!sO$!%U%->x!0zo,\O2S>|!$Qg'^!#9L/tQ!1;16;O1Q>o!y-4!v?,!#gZ%2S>}Q38!vb$f[O1fKf;Q>hQ>ofC!#IU%!}c$3Lf^Q<JO2S>~!s3%>nO2O3S?0Q!$o<,>r!$o$1>eQ>~O3S?1g0350S?!0N@$Og035j!0OA$?3!{H%3Lf_Q<MO2S?!2Iz&41O2S?5O!sH&>qQ?5O3S?6g036ZS?7Q4!$pc$9!0QS$000S?8!s/'!te$4_O1Q!0QV$?8!0QV&!sX$5O!0QQ$?:O4S?;Q>dQ5SQ4_Q?!sq+<Q5V!s8%!sq+?;O4S?=Q5YQ?<Q?=Q5Z!sH&?;Q!0R%$?8Q?:!s2&!t6&\O4S?>O4O4!uB$O4S??f=Q5^Q4_f=O2S?@Q?4Q>qg037US?A!vD+8@!vD&B!uu$4f0O6S?CQ?5Q?5Q5^!t?$5O2O>Q>rQ>r!s9&>rO2O9!wQ$TfCf:O1!1'_-!0U=$?D!x%+Q?6!w%'f0O3S?E!%[=1!xs$>eQ?DO3O2Q>gg038oQ!1Db$O6O!&Di&?0Q>hO3e!y:&oO2g03:]S?Ff^!#6A$>nO4O6O8fBO4Q>y!1%-8Uf0fM!#IE'U!#IEU!%@Z:C!#H<6!0vJ%}O1S?GO!0vHA3<LS?H!#HI??H!#HIF!#GqMQ>Kf5Q!#G^$:OQ?Gf2O!'-B$!#Gb>!#GQd!#GC$!t@%!&E-$3Q!#G8l!#G'H!tL%5!tL%S?I!#G/~!#G/3!tK%4!uq&<EO4S?J!#G3@?J!#G34?I!#G3>!#F}$!t9%6!xF'bO4Q>ZQ!#En@>\Q!#EK1!#Dh@!t2%;!uE'!#DlF!#DTR!t1%:O2S?K!t4$44O4S?L!#D[=!#DN,!#3o&g03=8S?MQ?G!#D@&?NO3S?OO3S?P!#:u2!#C~&?Q!#C~1!#C_'?Q!#C_B!u/%9O2S?RO1S?SO3S?T!#Ci$?UQ?QO5g03=c!#Ci{>qQ!ug+!#C`$?!&sz4!#CU>?L!#CU1?LO1S?W!#CU6?L!#CU-?W!#CU:!w23S?X!#CU4?X!#CU4?X!tg-UO1O2S?Y!#CU,?UO1S?ZO3S?[!#CU4?UO1Q?X!#@<&?ZO2O2S?\!#CU4!tJ&!#CU,?XQ?YQ?[!#CU:!sX$!#CU,!sV$O3fAQ?[!#CU4?XO2S?]Q?]Q>kQ?Y!#CU%?]O2Q!#CF-?Y!#CF-?[O2O8Q!#C<U?!#U@4!u~$!#C-5?OQ?T!#C-0!#B|&?S!#B|$^Q!#B|,?V!#=l'?1Q!#Bi&Q!#B_&!#BU'?KO2S?_!#BU-_O3S?`Q!#BP$!#AE/Q>dQ??f=Q!#@Q&Q?CQ?_Q?_!#@+&_O2O>Q?VQ?V!s9'V!#@+??RO2S?a!#@+,`Q!#?x<aO3O2Q?Ng03?Q!}y&!#?x-^Q?O!#?x'?TO2Q!#?s+?S!#?s,?\!#?s{i2u5sham!/J'$u!s+$!#?|Dp!#?oAA?S?b!#?o@b!#?oz!#``+!}O$c!#?q~!#?q&!#`G+3O2S?d!#?s~!#?s6!tN%!,GJ$2S?eO3S?f!#?u~!#?u0!tM%!,\J$2S?g!#?w'h!#?wAh!#?w5f!#?wA!#`/+6O2S?i!#?yx!t4%]!%RR%?j!#?{w!t3%!,@Q$2S?k!#?z'l!#?zP!#]H$9O2S?mO3S?nO3S?o!#?q;p!#?q;p!#?q?!t}%!,FU$2S?qO3S?r!#?m%sQ?pO5g03Ak!#?m~4AfL!vK%tO3S?u!#?lPl!#?l2lO1S?v!#?l7l!#?l/v!#?l;!w,2S?w!#?l5w!#?l5w!tg-s!#?l$x!#?l-sO1S?yO3S?z!#?l5sO1Q?w!#?l'y!#?l${!#?l5w!#?l3wQ?xQ?z!#?l;w!#?l1wQ?x!#?l$z!#?l5wO2S?|Q?|Q>kQ?x!#?l&|!#?l2x!#?l/z!#?l[!#b24!u~$!#?l6nQ?r!#?l9qO2S?}O3!#?l/u!#?lB3Lf_Q?kO2S?~!#?k-~O3S@0!#?kL~Q?~!#?X&~O2S@1O>Q?uQ?u!s<'uO2S@!#?q3!#>v$mQ?}O3S@3!tr0@0!sh$7Q!#\?'?:!tp$O1!tgBO8Q>q!#Z=&qO2S@4!tq$tQ!#[5&Q?B!s5$~f0O6S@5O;!t|&!tq0!1-G+?!1^W$2!w3&r!#@i0q!#@i-{!#Y^~!#zn0!#@`4!#zq4!2,L63CSS@6!%vS&!#@[5@6!#@Y%!2,L-!#zmGM!$Dk]1yfRf4Q4dg03D?S@7Q3hQ!#zU$L!#?b/!2?1'!#zU1L!tz$!#A4XSf5Q4dQ@7Q3iQ!#z=$?!tC0M!#A#$!05o3!#u1&OO!$HXA>Q!#A;4U!~p+U!#A;+!tU&jQ>SO3S@!+8S7!sU$JfU!#A-dTf6!t@'!#E?'5O2Q>U!#E?%S@9!#EB6!#A++@9fQ!#A+-Uf7Q@8Q>QO4fR!#A+-Vf8!t9'sQ>X!#B4%!sC$!vn5SO3Q3w!#@m/!1a{-!1y`W!t\'!#B/9!#we+Zf[!03{2S!sd$!#yl9>m!%`6'!#?P,=!vw0!+,/$2Q>_O3Q3}!#yEOYfZ!wJ,Q3w!#Bo/!v5-Q!2%7%!tF%4`Q!#y;$0O4S@:!#Bb@IQ2efIf;Q>fQ1CQ18g03DkS@;Q@7g03ESS@<Q4AfIf:O2S@=O1S@>!#uw&Cf9O3S@!+cs$@@O3S@A!zs01Q2jQ2Z!#qC$@B!2ug$S@C!#C@12[!#C@%@C!#C@&!2Hm,;!vn0Y!#E=%@DQ>nO3S@EQ2^O4S@FQ@CO5g03F!2[:0IQ!2w0$fT!#C?%QfPf8!1wqE54fJQ2efJf<!v<+Q!v7$Q!v2%Jf;O2S@GO1S@H!v2,!-;2$3S@!#dx2!%V#$\!v+$!1jF$!#Ce6@:!#Ce&!yh$b!s7$S@JO3f[!#Av,]Q1d!sA$!#Ce&]Q@J!#Ce8IQ!w]3S@K!#Ce4@KQ!wi'!s:/!tg,!%Ga$@LQ1a!z4%b!s:$S@MO3S@NfZ!tm-\!tm$FO1Q@K!tn%\Q@!%W^$@O!#Ce4!tJ&!#Ce,@KQ@LQ@NO4fZfZ!#Ce4!sX$!#Ce,!sV$O3f?Q@N!#Ce4@KO2S@PQ@PQ@BQ@L!#Ce%@P!#y&'!'Y}&!#@+%!sL$!#Cq-@N!#y#,Z!1tp,\!#Cx4!&^-'!s0%!#Cx$@E!#7x3!v9,1b!2fF$Q38!vY$!{M$If;Q@@Q@EfA!td'=Q3Lf\Q@D!|6$!#Cb/!z`43Lf]Q4`O2S@QO1S@RQ@<Q?5O1S@SO3S@TO!s\5HQ!sB%UO3S@VQ5SQ1D!1Jv&ES@WQ5V!s8%!t_$DO1S@X!#x4$@YQ5YQ@WQ@YQ5Z!sK&!#wA%O3S@Z!t:+O2S@[Q@TQ@U!#CX%1D!s%%!#xe%@\!s/']Q!#yX-DQ@\Q@X!tR'DQ@XQ@XO4S@!~_$_Q@;!#yX%@]!sh'`!#yX%!sq-@_O4S@a!t}$`Q@a!#yX%@]Q@_!u1&@\Q@^!u='!t6$5[!ue&bO4S@c!#y`%@;O4S@dQ@7!#ya$Q@7O2Q@RQ@HQ!1NU%D!vZ$QS@e!#{`&DQ5O!u-&f!tS$eQ@f!#zm&!uK%!,d%$@gQ@<Q@QQ@G!#FA/@GQ@Qf0O6O7Q@SQ@SQ5^!s`$SO2O>O7Q@IQ@I!#G0%@I!#aA,A!#aA'D!x{$!uH$h!u\$!yv%V!y$5!'<E%!#aS1!sL2>Q@h!sM$2Q@?g03Gh!#zY4!zx%EO2Q@!$LB$f@O4Q@O!#G`8Sf0fK!#G`'S!#z@h!#F{'!#a:LIXS@i!#a:?@i!#a:r4d!#z'-1]!#z'~!#z'$4d!#z'-1]!#z'~!#z'44d!#z'-1]!#z''@j!#a4~!#a4$4d!#z'-1]!#z'0@k!#a2@@k!#a24@j!#a294d!#z'-1]!#z'v4d!#z'-1]!#z'u4d!#z'-1]!#Bn$l!#z'+@m!#a/J!#3M+f<Q@<Q>eO1S@nQ?MQ1]!#E7'o!#B-$pO3S@q!#B11!#aF'@r!#aF:@r!#aF74d!#z9-1]f9O2S@s!z7%t!#aG$@uQ@rO5g03JD!#E+/!#aGj!uw-=!uw$qO1S@v!uw,!#D|'w!#D|3!#a[>@m!#a[1@mO1S@x!#a[6@m!#a[-@x!#a[:!wB3S@y!#Dt5y!#a[4@y!tg-!%_p$@z!#a[,@uO1S@{O3S@|!#a[4@uO1Q@y!tn%^Q@{!#Dt$}!#Dt5y!#a[2@yQ@zQ@|!#a[:!sX$!#Dt-yQ@zO3fAQ@|!#Dt5yO2S@~Q@~Q>kQ@z!#Dt&~!#a[1@z!#Dh/|!#a[Z@t!#Da4y!#a[8@pQ@tfC!#a$3!yv3?4O1SA0Q@<!wY&@lO2O1SA1O3SA2O!sY4vQ!sA%3O3SA4Q5S!#Cj%@ZQ@[QA2QA3!#CL%!#BA/Q@;Q@d!#ag$A0Q@v!s`$eQ@fQ!#@e$!#a|&O7SA5QA1QA1!#@U%A1!#@U&wQ@w!#@U&w!#zp7D!u?-s!u?%6!#@]+A4!uD4!#@\Bf<Q@nQA6!#@[&og03L4!~|&!#@[0^Q@tO2Q@p!#@[$BO4Q@}!#a=~!#zwlMdSA7!#@c?A7!#@cz!#zi~!#@W+!#z[~!#z[0!#@K&?eO3SA8!#@?~!#@?0!#z?+A9!#@3@A9!#@34A8!#@3A!#z1r!#@#&!#y{q!#?s&!#ym+A:!#?dXnQ@<Q?mO1SA!,pi$A<O3SA=!#yw:A>!#?W:A>!#?W??qO3SA?!#?H$A@QA>O5g03NP!#?H~!#?H%v!u[$tO1SAAO3SABO3SAC!#yvOA:!#?A1A:O1SAD!#?A6A!#]7,_QAD!#?A:!w+3SA!3:%5AE!#?A4A!3:%,A@O1O2SAF!#?A,A@O1SAGO3SAH!#?A4A@O1QA!3:%%^QA!3:%$A!3:%5!tJ&!#?A,AEQAFQAH!#?A:!sX$!#?A,!sV$O3fAQA!3:%5AEO2SAJQAJQ>kQA!3:%&AJ!#?A1A!3:%/AH!#?AZA!-AD4!u~$!#?A5A<QA?!#?AB!#?9$?~O1SAKO3SAL!#?17!sA$MO3SAN!#?13LQAM!#?1HA5QAKQAK!#>o&KO2SAOO>O7QACQAC!#>r%ACO2SAP!#>u1!#yf1AN!sW$!tZ2MQABQ?7!#\b+@^!u;$!#y{'!tp;O8Q@v!#Z-&vO2SAQ!tz$A!#A63~Q?tQ@5O7SARO;!u1+!t~0!#z%+A<!#z%%!#?e,A?O2QA<!#?e+AI!#y|~!#y|C!$TS$4O1O1SASQ!s%%!#?u1!2GV63P:SAT!2GVAAT!2GV54nO3Q=!2IS4!tq&i2v4suc!&|/$vi2w4pre!&|7$wi2x2f!3U'$x!tI1!#|;HPfSAU!#|;=AU!#|;62!%|{02!1@:-!$nYK!2^r&!3P&&f:fUO!&UK-WfVfUfQ!#<O0!%~$,AV!vP4!#^e8!uy+E!uy7QRSAW!uq7WfKfEO!2L=FHfGO4fDO4O2SAX!v?51n!v?/o!u:/Y!u:/!txBR>SAZ!tx7Z!tx&!tJ$!sy24e!#GuJRjSA[!#Gu@[!#Gusf!#Gu~!#Gu'f!#Gu~!#Gu7f!#Gu-\!#Gu~!#Gu%f!#Gu3]!#GuA]!#Gu5\!#Gu:f!#Guyf!#Guxf!#Gu3^!#GuHg03SVSA_Q18!$O_%mO4SA`O3SAa!#Gj;b!#Gj;b!#Gj8f!#Gj-c!#Gj%dQAbO5g03T@!#Gjv!uK%!$;&$tO4SAe!#GWP^!#GW2^O1SAf!#GW7^!#GW/f!#GW;!vq2SAg!#GW5g!#GW5!1J6+QAd!#GW$h!#GW-dO1SAiO3SAj!#GW5dO1QAgO!#GW&i!#GW$k!#GW5g!#GW3gQAhQAj!#GW;g!#GW1gQAh!#GW$j!#GW5gO2SAlQAlQ>kQAh!#GW&l!#GW2h!#GW/j!#GW[c!#GW4g!#GW9`QAc!#GW4!y\'?4Q?~O4!yl0~O4SAmQ?7Q4eQ!$v/,12ESA!+go$DSAoQ1FQ4e!$v/'An!$@n$O4SAp!sv%O1SAqQ5SQ4eQAo!#{L%ArQ5V!s8%!sh+ApO4SAsQ5YQArQAsQ5Z!sH&Ap!#z'%AnQ?:Q?>O4SAtO4O3QAqO4!$um%ef=O2SAu!$CU2@1O>QAeQAe!#HT&eO2SAv!#HTAmQAe!$C<%!uL'!v?'O2!v6,!v&$!uI$w!u@-Q!ui,w!sF'x!ui'w!ui2y!ui$xQAy!ui'w!si$!uX0Au!$D<$!$D1'@5O;!uM&!uB0!#Hp,`!#Hp5cO2QA`!#Hp,k!#Hp~!#HpB!#@`LUiSAz!#@`@z!#@`sg!#@`~!#@`'g!#@`~!#@`7g!#@`-{!#@`~!#@`%g!#@`3|!#@`A|!#@`5{!#@`:g!#@`yg!#@`xg!#@`3}!#aWRA_Q1C!#m1%;O4O3SA~O3SB0!#@f:B1!#@f:B1!#@f8g!#@f,B2!#@f$B3QB1O5g03VU!#@fv!uV2!#ZA$AO4SB4O3SB5!#@tP}!#@t2}O1SB6!#@t7}!#@t-B6!#@t:!w#3SB7!#@t4B7!#@t4B!4Sn+QB3O1O2SB8!#@t,B3O1SB9O3SB:!#@t4B3O1QB!4Sj%^QB9O2O2SB;!#@t4!tJ&!#@t,B7QB8QB:!#@t:!sX$!#@t,!sV$O3fAQB:!#@t4B7O2SB<QB<Q>kQB8!#@t%B<!#@t1B8!#@t-B:!#@tZB!+Ui4!u~$!#@t6~QB2!#aM=!yj'A0QAKO4SB=O3!z09!sD$>O3SB?!#_o2B=QB>!#>=&!$=|+12ESB@!#AM%BA!#AM/DQB@!#`@$O4SBB!t8%O1SBC!#>b%BA!#>b%BD!#>b%!sh-BBO4SBEQ5YQBDQBE!#>b%BAQBB!$=g%B@Q@^Q@cO4SBFO4O3QBC!#>s%!#b~2!#bs%B5QB!%7r&B5O2SBG!#AE@B?!sW$!v&2>QB4!#bs%!uY'!vf'!#AZ+DQ!v7$!uV$H!uM-Q!uv,H!sF'I!uv'H!uv2J!uv$IQBJ!uv'H!si$!ue2!#cs$!#ch'!#cN%!ud%!uY0!#A\,~!#A\4B2O2QA~!#A\+B;!#A\~!#A\Ag03X@SB!,ak$J!#cFGXmSBL!#cFABL!#cFVy2r!&c6$yi2z2aq!s2$zi2{2w!$WW${!tE0!u+3!u/-Q!u/7YYSBM!tf,!$^X$!u15Mf6!u3-6fWfQO3!3>D$!3<&/!v|;y!u,%!u#&!t=0g03ZE!u-?S!u-7[1SBN!tc/!%qM$!u05Nf7!u207fY!$[i$yO3Q!'YE&!u2M!s+$C!tG3g03[]SBO!#ga5!#H'7\ISBP!#H'?BP!#H'8!3460i2|3csr!s3$|!u/4!#Io-!tjM]5SBQ!tjAQ!tjG!tc%i2}4u!4A2&}!tk9g03]aSBR!tpK^LSBS!tpAS!tpL!#im/i2~3f!%+1%~!v\/!tjL_8SBT!tjAT!tjR!zP/~!vT0_d!th,!s%&!3>1'3O!32q$BU!|XB`PSBV!|XGV!|XMi302r!xb$30i313rs!s?$31!uG4!x{%~!s+$!|e7a<!uY0!uD/!#4~7aiSBW!#4~DW!#4~N30!u,B!t=1!t~+!t{/!yC8bUSBX!yCAX!yCK!ts&!tm0!yC0cA!yC1!#:n?cnSBY!uL-!#:n7Y!#:nM!v[=!t3-g03dZ!ttNeJSBZ!ttCZ!ttvf6!ttNfcSB[!ttC[!ttvgOSB\QB\!zM6!tw8h=SB]!twC]!twM!zQ1i323src!s?$2i333dst!s3$3!u,2hi!v{-!|N@iVSB^!|NA^!|NK!vn1i343dir!tn$!tl,4!tg6!#~Y7jBSB_!s[&!#~Y6B_!tc&!#~Y/!#}'5!~,1!sw&i351ii361wn01135010S2112?12>!s-33!s-%J12>4112L!s1$K12>5112N12^!sE0N!sE+4!3QH$!sB-!s4+u!s40K!t02!sM;5112x12w12v!s:%!s^-0101!sT1!sb43612z12y!s:%6!s7312K7!sY$!s=4!sp0|!s4,}!s4&~!u40~!uw+!su%!sE,K1311306!s=50!sm/305!sH3!s7H33132!sj+41134!sH+3!t-,!1Oq$i373mempB2137i383Hlf!zi$8i395H!554&!4[v&!&&E'!+$>,!yh$=fC!#MX,!sRB!s+$0!sL+!+%8,!+'9,!#Nf%!{-/i3:2He!t^$:i3;2H!ty%;i3<4rd!4pV$3!'-]$O!s2$!t^%!s8%:!s8$5!s2$2i3=2s!uP%=i3>3ro!#?I$>i3?4bas!t3%?i3@1E!s1$@o").
Qed.

(* ######################################################################### *)
(* 4. The executor                                                           *)
(* ######################################################################### *)

(** Run from [ss]'s pc for at most [fuel] instructions.  [dirs] is the
    caller's branch script: one boolean per [Branch] encountered, saying
    which way to go; the assumed path condition is recorded in the
    side-condition list.  Anything else that [sym_step] declines (an
    unrecognised address shape, a partially-overlapping reload, [ecall],
    a compressed encoding, an unresolvable [jalr]) stops the run,
    returning the state AT that instruction. *)
Fixpoint sym_exec (fuel : nat) (dirs : list bool) (rds : list expr)
                  (ss : sym_state) (acc : list sidecond)
  : sym_state * list sidecond :=
  match fuel with
  | O => (ss, acc)
  | S f =>
      match fetch_word segs (Z_to_bv 64 (s_pc ss)) with
      | None => (ss, acc)
      | Some w =>
          if is_ecall w then (ss, acc) else
          match decode_any w with
          | None => (ss, acc)
          | Some (i, sz) =>
              if negb (Z.eqb sz 4) then (ss, acc) else
              match i with
              | Branch c rs1 rs2 imm =>
                  match dirs with
                  | [] => (ss, acc)
                  | t :: dirs' =>
                      sym_exec f dirs' rds
                        (sjump ss (if t then (s_pc ss + bv_signed imm)%Z
                                   else (s_pc ss + 4)%Z))
                        (SCBr t c (sr_get (s_regs ss) rs1)
                                  (sr_get (s_regs ss) rs2) :: acc)
                  end
              | _ =>
                  match sym_step i ss rds with
                  | Some (ss', scs, rds') => sym_exec f dirs rds' ss' (scs ++ acc)
                  | None => (ss, acc)
                  end
              end
          end
      end
  end.

(** The accumulator only grows, so side conditions proved for the RESULT
    list cover every assumption made along the way. *)
Lemma sym_exec_acc : forall fuel dirs rds ss acc,
  exists pre, snd (sym_exec fuel dirs rds ss acc) = pre ++ acc.
Proof.
  induction fuel as [|f IH]; intros dirs rds ss acc; [exists []; reflexivity|].
  cbn [sym_exec].
  destruct (fetch_word segs (Z_to_bv 64 (s_pc ss))) as [w|]; [|exists []; reflexivity].
  destruct (is_ecall w); [exists []; reflexivity|].
  destruct (decode_any w) as [[i sz]|] eqn:Hdec; [|exists []; reflexivity].
  destruct (Z.eqb sz 4); cbn [negb]; [|exists []; reflexivity].
  destruct i;
    try (match goal with
         | |- context [ sym_step ?ii ss rds ] =>
             destruct (sym_step ii ss rds) as [[[ss2 scs2] rds2]|] eqn:Hstep;
               [ destruct (IH dirs rds2 ss2 (scs2 ++ acc)) as [pre Hpre];
                 exists (pre ++ scs2); rewrite <- app_assoc; exact Hpre
               | exists []; reflexivity ]
         end).
  (* Branch *)
  destruct dirs as [|t dirs']; [exists []; reflexivity|].
  destruct (IH dirs' rds (sjump ss (if t then (s_pc ss + bv_signed imm)%Z
                                else (s_pc ss + 4)%Z))
                     (SCBr t c (sr_get (s_regs ss) rs1) (sr_get (s_regs ss) rs2) :: acc))
    as [pre Hpre].
  exists (pre ++ [SCBr t c (sr_get (s_regs ss) rs1) (sr_get (s_regs ss) rs2)]).
  rewrite <- app_assoc. exact Hpre.
Qed.

Lemma scs_denot_app : forall base E l1 l2,
  scs_denot segs base E (l1 ++ l2) ->
  scs_denot segs base E l1 /\ scs_denot segs base E l2.
Proof.
  intros base E l1 l2 H. unfold scs_denot in *.
  split; apply Forall_forall; intros x Hx;
    rewrite Forall_forall in H; apply H, in_or_app; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* THE SOUNDNESS THEOREM                                               *)
(* ------------------------------------------------------------------ *)

(** If the executor reaches [ss'] from [ss] and every side condition it
    assumed holds under the valuation [E], then the concrete machine
    really does reach a state described by [ss'] — INCLUDING its memory,
    which is the base memory with the symbolic store log layered on.

    [sym_exec ... = (ss', scs)] is a CLOSED equation, checked by
    [vm_compute]. *)
Theorem sym_exec_sound : forall fuel dirs rds ss acc ss' scs E base rom ms,
  sym_exec fuel dirs rds ss acc = (ss', scs) ->
  scs_denot segs base E scs ->
  st_ok E base rom ss ms ->
  exists ms', msteps segs ms ms' /\ st_ok E base rom ss' ms'.
Proof.
  induction fuel as [|f IH]; intros dirs rds ss acc ss' scs E base rom ms Hex Hsc Hst.
  { cbn in Hex. injection Hex as <- <-. exists ms. split; [apply mst_refl|exact Hst]. }
  assert (Hstop : (ss, acc) = (ss', scs) ->
                  exists ms', msteps segs ms ms' /\ st_ok E base rom ss' ms').
  { intro HX. injection HX as <- <-. exists ms. split; [apply mst_refl|exact Hst]. }
  cbn [sym_exec] in Hex.
  destruct (fetch_word segs (Z_to_bv 64 (s_pc ss))) as [w|] eqn:Hf; [|exact (Hstop Hex)].
  destruct (is_ecall w) eqn:He; [exact (Hstop Hex)|].
  destruct (decode_any w) as [[i sz]|] eqn:Hd; [|exact (Hstop Hex)].
  destruct (Z.eqb sz 4) eqn:Hsz; cbn [negb] in Hex; [|exact (Hstop Hex)].
  apply Z.eqb_eq in Hsz. subst sz.
  destruct i;
    try (match type of Hex with
         | context [ sym_step ?ii ss rds ] =>
             destruct (sym_step ii ss rds) as [[[ss2 scs2] rds2]|] eqn:Hstep;
               [|exact (Hstop Hex)];
             destruct (sym_exec_acc f dirs rds2 ss2 (scs2 ++ acc)) as [pre Hpre];
             rewrite Hex in Hpre; cbn [snd] in Hpre; subst scs;
             assert (Hsc2 : scs_denot segs base E scs2)
               by (apply scs_denot_app in Hsc as [_ Hsc];
                   apply scs_denot_app in Hsc as [Hsc _]; exact Hsc);
             assert (Hsc' : scs_denot segs base E (pre ++ (scs2 ++ acc)))
               by exact Hsc;
             destruct (sym_step_sound E base rom ss ms ii ss2 scs2 w rds rds2
                         Hf He Hd Hstep Hsc2 Hst)
               as (msA & HstepA & HstA);
             destruct (IH dirs rds2 ss2 (scs2 ++ acc) ss' _ E base rom msA
                         Hex Hsc' HstA)
               as (msB & HmsB & HstB);
             exists msB; split; [| exact HstB];
             eapply mst_step;
               [ destruct Hst as (rr & -> & _); reflexivity
               | exact HstepA | exact HmsB ]
         end).
  (* Branch: the executor consumed one caller-supplied direction. *)
  destruct dirs as [|t dirs']; [exact (Hstop Hex)|].
  destruct Hst as (regs & -> & Hregs & Hlf).
  destruct (sym_exec_acc f dirs' rds
              (sjump ss (if t then (s_pc ss + bv_signed imm)%Z else (s_pc ss + 4)%Z))
              (SCBr t c (sr_get (s_regs ss) rs1) (sr_get (s_regs ss) rs2) :: acc))
    as [pre Hpre].
  rewrite Hex in Hpre. cbn [snd] in Hpre. subst scs.
  assert (Hhd : sc_denot segs base E
                  (SCBr t c (sr_get (s_regs ss) rs1) (sr_get (s_regs ss) rs2))).
  { apply scs_denot_app in Hsc as [_ Hsc]. inversion Hsc; assumption. }
  cbn [sc_denot] in Hhd.
  rewrite <- !Hregs in Hhd.
  assert (HstA : st_ok E base rom
                   (sjump ss (if t then (s_pc ss + bv_signed imm)%Z else (s_pc ss + 4)%Z))
                   (mkst regs (if t then btgt (Z_to_bv 64 (s_pc ss)) (bv_signed imm)
                               else v_addi (Z_to_bv 64 (s_pc ss)) 4)
                         (mem_denot E base (s_log ss)) rom)).
  { eexists; split; [| split; [exact Hregs | exact Hlf]].
    cbn [s_pc s_log sjump]. destruct t; [rewrite btgt_lit | rewrite v_addi_lit]; reflexivity. }
  destruct (IH dirs' rds _ _ ss' _ E base rom _ Hex Hsc HstA) as (msB & HmsB & HstB).
  exists msB. split; [| exact HstB].
  eapply mst_step; [ reflexivity | | exact HmsB ].
  destruct t.
  - exact (step_branch_tk_gen segs regs _ (mem_denot E base (s_log ss)) rom
             w c rs1 rs2 imm Hf He Hd Hhd).
  - exact (step_branch_ft_gen segs regs _ (mem_denot E base (s_log ss)) rom
             w c rs1 rs2 imm Hf He Hd Hhd).
Qed.

(** Continuation form — the shape a per-binary proof actually uses:
    execute a block reflectively, then keep going with the tactic layer
    (or the shape library) from the resulting state. *)
Lemma sym_exec_msteps : forall fuel dirs rds ss ss' scs E base rom ms,
  sym_exec fuel dirs rds ss [] = (ss', scs) ->
  scs_denot segs base E scs ->
  st_ok E base rom ss ms ->
  exists ms', msteps segs ms ms' /\ st_ok E base rom ss' ms'.
Proof. intros. eapply sym_exec_sound; eauto. Qed.

(** ** The FACTORABLE form

    [sym_exec_sound]/[sym_exec_msteps] hand back an EXISTENTIAL machine
    state together with an [st_ok] describing it.  That is the right
    thing for a tactic that immediately consumes both ([SymTac]'s
    [sym_block] destructs them into the goal it is standing in), but it
    is the wrong thing for a lemma STATEMENT: [st_ok] hides the exit
    register file under one more existential, so the caller cannot name
    it in a conclusion.

    Unfolding [st_ok] once puts the register file in front, which is
    what a per-iteration loop-body lemma needs:

      Lemma body : <pre> ->
        exists R, <facts about R> /\ msteps segs ms (mkst R pc' mem' rom).

    Now the block's exit register file IS the lemma's witness, the
    caller [destruct]s the lemma at the top of the enclosing proof, and
    [R] stays in scope for the whole of it.  That is exactly the shape
    [DrainAlg]'s [Hread] hypothesis and a Hoare loop rule ask for, and
    exactly what the pre-[sym_block] [stepiv] style could express only
    because its exit register file was a concrete [regupd] chain.

    [log_flat] is deliberately NOT exported: it is an internal
    invariant of one executor run (a following block starts from an
    EMPTY log, where it is [True]), and carrying it would put a second
    conjunct into every factored statement for nothing. *)
Theorem sym_exec_ex : forall fuel dirs rds ss acc ss' scs E base rom ms,
  sym_exec fuel dirs rds ss acc = (ss', scs) ->
  scs_denot segs base E scs ->
  st_ok E base rom ss ms ->
  exists R, regs_ok E (s_regs ss') R
         /\ msteps segs ms (mkst R (Z_to_bv 64 (s_pc ss'))
                                 (mem_denot E base (s_log ss')) rom).
Proof.
  intros fuel dirs rds ss acc ss' scs E base rom ms Hex Hsc Hst.
  destruct (sym_exec_sound fuel dirs rds ss acc ss' scs E base rom ms Hex Hsc Hst)
    as (ms' & Hms & (R & Heq & Hregs & _)).
  exists R. split; [exact Hregs|]. rewrite <- Heq. exact Hms.
Qed.

End WithSegs.

(* ######################################################################### *)
(* 5. Tactic layer                                                           *)
(* ######################################################################### *)

(** Normalize an [edenot] result into the [v_*] value shapes the rest of
    the library (StepTac's [sp_norm], [bveq], [getr_resolve]) expects. *)
End WithFP1.
Ltac sym_val_norm :=
  cbn [edenot sr_get nth ridx bv_eqb s_regs s_pc];
  rewrite ?alu_add, ?alu_sub, ?alu_and, ?alu_or, ?alu_xor,
          ?alu_slt, ?alu_sltu, ?alu_sll, ?alu_srl, ?alu_sra.
