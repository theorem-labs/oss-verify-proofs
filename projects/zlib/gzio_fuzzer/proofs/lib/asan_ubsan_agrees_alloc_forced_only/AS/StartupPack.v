(* SPDX-License-Identifier: MIT *)
(**

    projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupHSAsan.v and projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupJSAsan.v write each [acs] table as one large constructor term, so the .glob records
    every constructor and record-field occurrence (4.3 MB and 1.05 MB of .glob for 0.26 MB and 0.08 MB of .vo). Here
    a table is a list of numerals in prefix code, and [unpack_acs] reads it back; the tables become
    [Definition X : acs := Eval vm_compute in unpack_acs [...]], so each definition's body is the same normal form
    as before (checked by reflexivity against the old text), and the source names only [unpack_acs].

    The code: a constructor is its index among its type's constructors, then its arguments in order; Z and nat
    are one numeral; bool is 0 / 1; a list is its length, then its elements; an option is 0, or 1 then the value; a
    record is its fields in declaration order; a pair is its two components. *)

From Stdlib Require Import ZArith List Bool String Ascii.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition PR (A : Type) : Type := list Z -> option (A * list Z).

Definition bindp {A B : Type} (m : option (A * list Z)) (k : A -> list Z -> option (B * list Z)) :
    option (B * list Z) :=
  match m with Some (a, r) => k a r | None => None end.

Definition pz : PR Z := fun ts => match ts with z :: r => Some (z, r) | [] => None end.
Definition pn : PR nat := fun ts => match ts with z :: r => Some (Z.to_nat z, r) | [] => None end.
Definition pb : PR bool := fun ts => match ts with z :: r => Some (Z.eqb z 1, r) | [] => None end.

Definition palu : PR aluop := fun ts =>
  match ts with
  | t :: r =>
      if t =? 0 then Some (ALU_ADD, r) else if t =? 1 then Some (ALU_SUB, r) else if t =? 2 then Some (ALU_SLL, r)
      else if t =? 3 then Some (ALU_SLT, r) else if t =? 4 then Some (ALU_SLTU, r) else if t =? 5 then Some (ALU_XOR, r)
      else if t =? 6 then Some (ALU_SRL, r) else if t =? 7 then Some (ALU_SRA, r) else if t =? 8 then Some (ALU_OR, r)
      else if t =? 9 then Some (ALU_AND, r) else None
  | [] => None
  end.

Definition pmul : PR mulop := fun ts =>
  match ts with
  | t :: r =>
      if t =? 0 then Some (M_MUL, r) else if t =? 1 then Some (M_MULH, r) else if t =? 2 then Some (M_MULHSU, r)
      else if t =? 3 then Some (M_MULHU, r) else if t =? 4 then Some (M_DIV, r) else if t =? 5 then Some (M_DIVU, r)
      else if t =? 6 then Some (M_REM, r) else if t =? 7 then Some (M_REMU, r) else None
  | [] => None
  end.

Fixpoint pexpr (f : nat) (ts : list Z) {struct f} : option (expr * list Z) :=
  match f with
  | O => None
  | S f' =>
      match ts with
      | t :: r =>
          if t =? 0 then bindp (pz r) (fun z r1 => Some (ELit z, r1))
          else if t =? 1 then bindp (pn r) (fun n r1 => Some (EVar n, r1))
          else if t =? 2 then bindp (palu r) (fun o r1 => bindp (pexpr f' r1) (fun a r2 =>
                                bindp (pexpr f' r2) (fun b r3 => Some (EAlu o a b, r3))))
          else if t =? 3 then bindp (palu r) (fun o r1 => bindp (pexpr f' r1) (fun a r2 =>
                                bindp (pexpr f' r2) (fun b r3 => Some (EAluw o a b, r3))))
          else if t =? 4 then bindp (pmul r) (fun o r1 => bindp (pexpr f' r1) (fun a r2 =>
                                bindp (pexpr f' r2) (fun b r3 => Some (EMd o a b, r3))))
          else if t =? 5 then bindp (pmul r) (fun o r1 => bindp (pexpr f' r1) (fun a r2 =>
                                bindp (pexpr f' r2) (fun b r3 => Some (EMdw o a b, r3))))
          else if t =? 6 then bindp (pb r) (fun sx r1 => bindp (pn r1) (fun lo r2 => bindp (pn r2) (fun n r3 =>
                                bindp (pexpr f' r3) (fun e r4 => Some (EExt sx lo n e, r4)))))
          else if t =? 7 then bindp (pb r) (fun sx r1 => bindp (pn r1) (fun k r2 => bindp (pz r2) (fun i r3 =>
                                bindp (pn r3) (fun n r4 => Some (EBlob sx k i n, r4)))))
          else None
      | [] => None
      end
  end.

Fixpoint plist_n {A : Type} (p : PR A) (n : nat) (ts : list Z) {struct n} : option (list A * list Z) :=
  match n with
  | O => Some ([], ts)
  | S n' => bindp (p ts) (fun a r => bindp (plist_n p n' r) (fun l r' => Some (a :: l, r')))
  end.

Definition plist {A : Type} (p : PR A) : PR (list A) := fun ts => bindp (pn ts) (fun n r => plist_n p n r).

Definition ppair {A B : Type} (pa : PR A) (pb' : PR B) : PR (A * B) :=
  fun ts => bindp (pa ts) (fun a r => bindp (pb' r) (fun b r' => Some ((a, b), r'))).

Definition popt {A : Type} (p : PR A) : PR (option A) := fun ts =>
  match ts with
  | t :: r => if t =? 0 then Some (None, r) else bindp (p r) (fun a r' => Some (Some a, r'))
  | [] => None
  end.

Section Tables.
Variable F : nat.  (** the fuel of [pexpr]: any bound on an expression's size, e.g. the table's length *)

Definition pe : PR expr := pexpr F.
Definition psaddr : PR saddr := fun ts => bindp (pe ts) (fun b r => bindp (pz r) (fun o r' => Some (SA b o, r'))).
Definition psentry : PR sentry := fun ts =>
  bindp (psaddr ts) (fun a r => bindp (pn r) (fun w r1 => bindp (pe r1) (fun v r2 => Some (SE a w v, r2)))).

Definition pkentry : PR kentry := fun ts =>
  match ts with
  | t :: r =>
      if t =? 0 then bindp (psaddr r) (fun a r1 => bindp (pn r1) (fun w r2 => bindp (pe r2) (fun v r3 =>
                       Some (KWord a w v, r3))))
      else if t =? 1 then bindp (psaddr r) (fun a r1 => bindp (pe r1) (fun n r2 => Some (KZero a n, r2)))
      else if t =? 2 then bindp (psaddr r) (fun a r1 => bindp (pe r1) (fun n r2 => bindp (pn r2) (fun k r3 =>
                       Some (KBlob a n k, r3))))
      else if t =? 3 then bindp (pz r) (fun lo r1 => bindp (pz r1) (fun hi r2 => Some (KImg lo hi, r2)))
      else if t =? 4 then bindp (pe r) (fun e r1 => bindp (pz r1) (fun m r2 => Some (KAlign e m, r2)))
      else if t =? 5 then bindp (pe r) (fun e r1 => bindp (pz r1) (fun lo r2 => bindp (pz r2) (fun hi r3 =>
                       Some (KRange e lo hi, r3))))
      else if t =? 6 then bindp (psaddr r) (fun a r1 => bindp (pe r1) (fun n r2 => Some (KWr a n, r2)))
      else if t =? 7 then bindp (psaddr r) (fun a1 r1 => bindp (pe r1) (fun n1 r2 => bindp (psaddr r2) (fun a2 r3 =>
                       bindp (pe r3) (fun n2 r4 => Some (KDisj a1 n1 a2 n2, r4)))))
      else if t =? 8 then bindp (psaddr r) (fun a r1 => bindp (pe r1) (fun n r2 => bindp (pz r2) (fun c r3 =>
                       Some (KFill a n c, r3))))
      else if t =? 9 then bindp (psaddr r) (fun a r1 => bindp (pe r1) (fun n r2 => Some (KUnk a n, r2)))
      else None
  | [] => None
  end.

Definition psym : PR sym_state := fun ts =>
  bindp (pz ts) (fun pc r1 => bindp (plist pe r1) (fun regs r2 => bindp (plist psentry r2) (fun lg r3 =>
  bindp (plist pkentry r3) (fun kn r4 => bindp (pn r4) (fun nx r5 => bindp (popt psaddr r5) (fun rs r6 =>
  Some (SSR pc regs lg kn nx rs, r6))))))).

Definition pmkind : PR mkind := fun ts =>
  match ts with
  | t :: r =>
      if t =? 0 then Some (KRW, r) else if t =? 1 then Some (KRWLAZY, r) else if t =? 2 then Some (KNONE, r)
      else if t =? 3 then Some (KNONELAZY, r) else if t =? 4 then Some (KFOG, r) else if t =? 5 then Some (KHOLE, r)
      else None
  | [] => None
  end.

Definition pamap : PR amap := fun ts =>
  bindp (pe ts) (fun b r1 => bindp (pe r1) (fun l r2 => bindp (pmkind r2) (fun k r3 => Some (AM b l k, r3)))).

Definition pafd : PR afd := fun ts =>
  match ts with
  | t :: r =>
      if t =? 0 then Some (FdStd, r)
      else if t =? 1 then bindp (pn r) (fun k r1 => bindp (pe r1) (fun l r2 => bindp (pe r2) (fun o r3 =>
                            Some (FdFile k l o, r3))))
      else if t =? 2 then Some (FdDir, r)
      else None
  | [] => None
  end.

Definition pacs : PR acs := fun ts =>
  bindp (psym ts) (fun ss r1 => bindp (plist pamap r1) (fun maps r2 => bindp (pz r2) (fun tot r3 =>
  bindp (pz r3) (fun ylo r4 => bindp (pz r4) (fun eag r5 => bindp (plist (ppair pe pe) r5) (fun vis r6 =>
  bindp (plist (ppair pe pe) r6) (fun gh r7 => bindp (pz r7) (fun ab r8 => bindp (pe r8) (fun brk r9 =>
  bindp (pafd r9) (fun fd r10 => bindp (pb r10) (fun tid r11 =>
  Some (ACS ss maps tot ylo eag vis gh ab brk fd tid, r11)))))))))))).
End Tables.

(** A table that does not read back whole gives a fixed empty [acs]; the reflexivity check against the old text
    rules that out for every table that is laid. *)
Definition acs_empty : acs :=
  ACS (SSR 0 [] [] [] 0 None) [] 0 0 0 [] [] 0 (ELit 0) FdStd false.

Definition unpack_acs (ts : list Z) : acs :=
  match pacs (List.length ts) ts with Some (a, []) => a | _ => acs_empty end.

(** The numerals of a string: decimal, '-' makes the numeral negative, any other character ends a numeral. *)
Fixpoint toks_go (s : string) (cur : Z) (has neg : bool) (out : list Z) : list Z :=
  match s with
  | EmptyString => List.rev (if has then (if neg then - cur else cur) :: out else out)
  | String c s' =>
      let n := Z.of_nat (nat_of_ascii c) in
      if (48 <=? n) && (n <=? 57) then toks_go s' (cur * 10 + (n - 48)) true neg out
      else if n =? 45 then toks_go s' cur has true out
      else toks_go s' 0 false false (if has then (if neg then - cur else cur) :: out else out)
  end.

Definition unpack_acs_s (s : string) : acs := unpack_acs (toks_go s 0 false false []).

(** The same over a list of strings, each cut at a space: one long string literal overflows Coq's stack (a string
    is a nested term, one level per character). *)
Definition unpack_acs_ss (ss : list string) : acs :=
  unpack_acs (List.flat_map (fun s => toks_go s 0 false false []) ss).
