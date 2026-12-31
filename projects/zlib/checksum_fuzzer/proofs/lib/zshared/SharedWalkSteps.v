(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the branch and jump cases of StepFast's next-pc computation kept for a symbolic
   pc, as the shared walks' next-pc hook, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StepFast.v (lines 1440-1465: direct_pc),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; in a module StepH, the library's fast Ltac2 stepper sfF_step_
   copied with two hooks added, one for the instruction fetch and one for the next pc, for the shared walks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 896-1261: sfF_step_,
   sfF_step), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the low part of an auipc pair stepped as a load, jalr or addi anywhere after its
   auipc; the decode and step lines as in StepF, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 607-609, 623: amo_step,
   evtF_ecall), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the low-part loads ld and lbu of an auipc pair stepped by one lemma each; the goal
   match, cell lookup and conclusion lines as in StepF, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 258-259, 604, 623:
   mem_after_store_fast, amo_step, evtF_ecall), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise. *)
(* Modified by Theorem Labs, 2026-12: the shared walks' symbolic step with the instruction read from the folded code list; the goal match and decode lines as in StepF, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 604, 607: amo_step), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 4
   comments are reworded in the modules SymFast (1), SymLo (1), SymStep2 (2); a new comment says what the modules hold;
   the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymFast.v,
   sha256 1605c293e32c59c31749c2ff7f4460d9f2bf90023745c13c109487b14b39eedf;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymLo.v,
   sha256 25a0a6c223aa900204844f5e373d12d53f6eed51a3d8d78db95681fd586cce8a;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymLd.v,
   sha256 c87c583cabf1f626611e012077bd76f4fcc14066791276bac35ede441507b0d1;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymStep2.v,
   sha256 f7ed11e300e2d4ccab0f18a5585b2a911b87673ca56ba0d70f593b01d545d889. *)
(* 4 modules, each named after the file that it was; other files name them SharedWalkSteps.<module>. What they hold:
   - definitions, lemmas and tactics for walks in which the image and the addresses are variables: SymFast, SymLo,
     SymLd, SymStep2. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From Ltac2 Require Ltac2 Printf Bool.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MachineStepsAndNumberGoals
  MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair CodeAt SymStep OffsetLo SymAmo.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module SymFast.
(* module SymFast (shared walk): the shared walks' two hooks for the library's fast stepper with hooks
   (module StepH, the library's sfF_step_ with a fetch hook and a next-pc hook), for walks whose base address [a] and
   image are variables.  Concrete walks use the library's own stepper (StepF.v's sfF_step_), not module StepH.
   - hyp_fetch: the word from a hypothesis [fetch_word segs (Z_to_bv 64 (a + k)) = Some w] for the goal's segs and
     pc (made from the code hypothesis, CodeAt.v / SymStep2.sfetchq); that hypothesis is the fetch proof;
   - sym_direct_pc: at a symbolic pc [p], the next pc of an instruction that is not a jump or branch is left as the
     semantics gives it ([bv_add p (Z_to_bv 64 sz)], no proof) and put back in the form [a + k'] after the step by
     one lemma (evtF_pc_add); a branch or internal jal gets the targets [p + imm] and [p + sz] left unnormalized,
     so the library's pc lemmas (sf_btgt, sf_branch_pc) still check by eq_refl; a jalr only with rd = x0 (ret,
     jr: no link value at a symbolic pc); the callers use the Ltac1 path for the other jalr. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineStepsAndNumberGoals.ZBridge MachineSteps_FastStepsAndStepDiet.StepFast.
Import StepF.
Import OffsetPair CodeAt SymStep.
Module StepH.
(* module StepH (shared walk): the library's fast Ltac2 stepper
   (sfF_step_ in asan_agrees_alloc_forced_only/LibA/StepF.v) with two hooks, for the shared walks (concrete walks
   use sfF_step_ itself):
   - h_fetch segs pc: the instruction word at the goal's pc, and a builder of the proof
     [fetch_word segs (Z_to_bv 64 pc) = Some w];
   - h_pc x i pc sz pc1: the next pc and its proof.
   Module SymFast gives the shared walks' hooks. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineStepsAndNumberGoals.ZBridge MachineSteps_FastStepsAndStepDiet.StepFast.
Import StepF.
Import ListNotations.
Open Scope Z_scope.

Import Ltac2.Ltac2 Ltac2.Printf.
Import Ltac2.Bool.
Import Ltac2.Bool.BoolNotations.
Set Default Proof Mode "Classic".

Ltac2 Type sf_hooks := {
  h_fetch : constr -> constr -> constr * (sf_ctx -> constr);
  h_pc : sf_ctx -> constr -> constr -> constr -> constr -> (constr * constr option) option
}.

Ltac2 sfH_step_ (hk : sf_hooks) (ph : int ref) (z : bool) : unit :=
  let stop (k : int) := ph.(contents) := k; stop k in
  lazy_match! goal with
  | [ |- evtF ?segs ?rng ?q (MS ?r ?f (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) ] =>
    stop 1;
    let (w, fetch_pf) := hk.(h_fetch) segs pc in
    (match reg_int w with
     | Some n => if Int.equal n 115 then sf_fail "ecall" else ()
     | None => let ec := eval vm_compute in (is_ecall $w) in (lazy_match! ec with false => () | _ => sf_fail "ecall" end)
     end);
    let d := tm "decode" (fun () => eval vm_compute in (decode_any $w)) in
    let (i, sz) := lazy_match! d with Some (?i, ?sz) => (i, sz) | _ => sf_fail "undecodable" end in
    let rd := lazy_match! i with
      | OpImm _ ?rd _ _ => Some rd | ShiftImm _ ?rd _ _ => Some rd | Op _ ?rd _ _ => Some rd | OpImm32 ?rd _ _ => Some rd
      | ShiftImm32 _ ?rd _ _ => Some rd | Op32 _ ?rd _ _ => Some rd | Lui ?rd _ => Some rd | Auipc ?rd _ => Some rd
      | Mul _ ?rd _ _ => Some rd | Mul32 _ ?rd _ _ => Some rd | Jal ?rd _ => Some rd | Jalr ?rd _ _ => Some rd
      | Load _ _ ?rd _ _ => Some rd
      | Branch _ _ _ _ => None | Store _ _ _ _ => None
      | _ => sf_fail "unsupported instruction"
      end in
    let rd := match rd with
      | Some rd => (match reg_int rd with Some n => if Int.equal n 0 then None else Some rd | None => sf_fail "rd" end)
      | None => None
      end in
    (if is_concrete_map r then () else sf_fail "symbolic register file");
    stop 2;
    let body := tm "exec_abs" (fun () => exec_abs sz i f pc fc rv) in
    let ru := lazy_match! r with mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => eval cbv beta iota delta [mkR] in $r | _ => r end in
    let hit := { contents := false } in
    let body := tm "resolve" (fun () => resolve (kof reference:(reg_get)) (kof reference:(bvmap_set)) ru 0 body hit) in
    let rnew := if hit.(contents) then ru else r in
    let body := Constr.Unsafe.substnl [rnew] 0 body in
    stop 3;
    let x := tm "mk_ctx" (fun () => mk_ctx z) in
    let qchk := match Constr.Unsafe.kind q with Constr.Unsafe.Evar _ _ => [] | _ => [q] end in
    let trig := { contents := [] } in
    let bad_t (t : constr) : bool :=
      let id0 := (x.(idioms_seen)).(contents) in
      (x.(idioms_seen)).(contents) := false;
      let r := bad x t in
      (if (x.(idioms_seen)).(contents) then (if r then () else trig.(contents) := t :: trig.(contents))
       else (x.(idioms_seen)).(contents) := id0);
      (if id0 then (x.(idioms_seen)).(contents) := true else ());
      r in
    (x.(qmode)).(contents) := true;
    (if tm "rest" (fun () => List.exist (fun t => if bad_t t then (if sf_debug then printf "STEPFAST-BADREST: %t@ CULPRIT: %t" t (bad_culprit x t) else ()); true else false)
                                        qchk) then ((x.(qmode)).(contents) := false; sf_fail "rest not normal") else ());
    (x.(qmode)).(contents) := false;
    (if tm "rest" (fun () => List.exist (fun t => if bad_t t then (if sf_debug then printf "STEPFAST-BADREST: %t@ CULPRIT: %t" t (bad_culprit x t) else ()); true else false)
                                        [f; fc; rv; m; ro]) then sf_fail "rest not normal" else ());
    (if List.exist (fun t => let t' := eval cbv delta [mkR] in $t in if Constr.equal t t' then false else true) [f; fc; rv; m; ro; ru]
     then sf_fail "mkR in state" else ());
    let rdpath := match rd with Some rd => Some (key_path rd) | None => None end in
    stop 4;
    let dirty := tm "dirty" (fun () => List.rev (dirty_leaves x trig rdpath rnew [] [])) in
    stop 5;
    (match trig.(contents) with
     | [] => ()
     | tl =>
       if z then
         (if tm "idioms" (fun () => idioms_hit (List.fold_left (fun acc t => '(($acc, $t))) 'tt (List.rev tl)))
          then sf_fail "idioms" else ())
       else ()
     end);
    let ops := lazy_match! i with
      | OpImm ALU_ADD _ ?a _ => [a] | Op ALU_ADD _ ?a ?b => [a; b]
      | Jalr _ ?a _ => [a] | Load _ _ _ ?a _ => [a] | Store _ ?a _ _ => [a]
      | _ => []
      end in
    let susp_op := List.exist (fun k => match reg_int k with
                             | Some 0 => false
                             | Some _ => let l := tree_get (key_path k) ru in suspicious x l
                             | None => true
                             end) ops in
    (if (x.(uz_seen)).(contents) then
       (if susp_op then
          ((if sf_debug then List.iter (fun k => match reg_int k with Some 0 => () | Some _ => printf "STEPFAST-SUSP: %t" (tree_get (key_path k) ru) | None => () end) ops else ());
           sf_fail "suspicious operand")
        else if List.exist (fun (_, l) => risky x l) dirty then sf_fail "risky dirty leaf" else ())
     else ());
    let dirty := List.map (fun (p, l) => (p, leaf_cbv l)) dirty in
    let iv := Ltac1.of_constr i in
    let (fwp, ecp, dcp) := tm "vmeqs" (fun () =>
      let iz := mk_app (gref reference:(prod)) [| gref reference:(instr); gref reference:(Z) |] in
      (fetch_pf x,
       vm_eq (gref reference:(bool)) (mk_app (gref reference:(is_ecall)) [| w |]) (gref reference:(false)),
       vm_eq (mk_app (gref reference:(option)) [| iz |]) (mk_app (gref reference:(decode_any)) [| w |])
             (mk_app (gref reference:(Some)) [| iz; mk_app (gref reference:(pair)) [| gref reference:(instr); gref reference:(Z); i; sz |] |]))) in
    let mr := gref reference:(machine_state) in
    let mrr := mk_app (gref reference:(machine_result)) [| mr |] in
    let ok := gref reference:(MachineOk) in
    let cms := gref reference:(MS) in
    let wd := mk_app (gref reference:(bv)) [| x.(c_n64) |] in
    let ty_mem := '(word -> option byte) in
    let clear_hyps := { contents := [] } in
    let joint (pass : unit -> unit) (l : (constr * constr) list) : constr list * constr :=
      let (ty, t) := tup l in
      let (h, tn) := tm "norm" (fun () => small_goal pass t ty) in
      (if sf_timing then printf "NORMED %t ~> %t" t tn else ());
      clear_hyps.(contents) := h :: clear_hyps.(contents);
      (untup (List.length l) tn, Control.hyp h) in
    let dpaths := List.map (fun (p, _) => p) dirty in
    let draws := List.map (fun (_, l) => l) dirty in
    stop 6;
    let accp := mk_app (gref reference:(acc_in)) [| rng |] in
    let acc_cert (a : constr) (nb : constr) : constr :=
      let (an, pn) := match direct_addrF x a with
        | Some (an, pn) => (an, pn)
        | None =>
            let vt := mk_vt x in
            let (h, an) := tm "normaddr" (fun () => small_goal (fun () => sf_vnorm_for2 vt i) a wd) in
            clear_hyps.(contents) := h :: clear_hyps.(contents);
            (an, Control.hyp h)
        end in
      let pty := '(prod word nat) in
      let ent := mk_app (gref reference:(pair)) [| wd; gref reference:(nat); an; nb |] in
      let lst := mk_app (gref reference:(cons)) [| pty; ent; mk_app (gref reference:(nil)) [| pty |] |] in
      let fty := mk_app (gref reference:(Forall)) [| pty; accp; lst |] in
      let h := Fresh.in_goal @sfA in
      let hv := Ltac1.of_ident h in
      let tyv := Ltac1.of_constr fty in
      tm "accs" (fun () => ltac1:(hv tyv |- assert (hv : tyv) by solve_accs) hv tyv);
      clear_hyps.(contents) := h :: clear_hyps.(contents);
      mk_app (gref reference:(sf_acc_conv)) [| rng; a; an; nb; pn; Control.hyp h |] in
    let (eqp, ms1, fpp) := lazy_match! body with
    | EDone (Core ?r1 ?f1 ?pc1 ?fc1 ?rv1) =>
        (if Constr.equal f1 f then () else sf_fail "F changed");
        (if Constr.equal fc1 fc then () else sf_fail "fcsr changed");
        (if Constr.equal rv1 rv then () else sf_fail "resv changed");
        let rdc := match rdpath with
          | Some p => [(p, tree_get p r1)]
          | None => (if Constr.equal r1 rnew then () else sf_fail "changed registers"); []
          end in
        let lcomps := List.append rdc dirty in
        stop 61;
        let dpc := tm "direct_pc" (fun () => hk.(h_pc) x i pc sz pc1) in
        stop 62;
        let pcsmall := match dpc with None => true | _ => false end in
        let raws := List.append (List.map (fun (_, v) => v) lcomps) (if pcsmall then [pc1] else []) in
        let k := List.length raws in
        (match raws with [] => () | _ => () end);
        let (norms, hj) := match raws with
          | [] => ([], gref reference:(I))
          | [v] =>
              (match (lazy_match! i with OpImm ALU_ADD _ _ _ => tm "direct" (fun () => direct_addiF x z v) | _ => None end) with
               | Some (vn, pf) => ([vn], pf)
               | None => joint (fun () => sf_passes x z i) [(wd, v)]
               end)
          | _ => joint (fun () => sf_passes x z i) (List.map (fun v => (wd, v)) raws)
          end in
        let lnorms := List.firstn (List.length lcomps) norms in
        let pcn := match dpc with
          | Some (pcn, _) => pcn
          | None => List.last norms
          end in
        let r1n := List.fold_left2 (fun t (p, _) vn => tree_set p vn t) r1 lcomps lnorms in
        let ms1 := mk_app cms [| r1n; f; pcn; fc; rv; m; ro |] in
        stop 63;
        let e1 :=
          match raws with
          | [] => None
          | _ =>
              let tys := List.map (fun _ => wd) raws in
              let projs := tup_proj tys (mk_rel 1) in
              let lprojs := List.firstn (List.length lcomps) projs in
              let rh := List.fold_left2 (fun t (p, _) pr => tree_set p pr t) r1 lcomps lprojs in
              let pch := if pcsmall then List.last projs else (match dpc with Some (_, None) => pcn | _ => pc1 end) in
              let fn := mk_lam @t (tup_ty tys) (mk_app ok [| mr; mk_app cms [| rh; f; pch; fc; rv; m; ro |] |]) in
              let (_, traw) := tup (List.map (fun v => (wd, v)) raws) in
              let (_, tnorm) := tup (List.map (fun v => (wd, v)) norms) in
              Some (mk_app (gref reference:(sf_congT)) [| tup_ty tys; fn; traw; tnorm; hj |], pch)
          end in
        let eqp := match dpc with
          | Some (_, Some pf) =>
              let fn2 := mk_lam @y wd (mk_app ok [| mr; mk_app cms [| r1n; f; mk_rel 1; fc; rv; m; ro |] |]) in
              let e2 := mk_app (gref reference:(sf_cong1)) [| fn2; pc1; pcn; pf |] in
              (match e1 with
               | None => e2
               | Some (e, _) =>
                   mk_app (gref reference:(sf_transMR)) [| mk_app ok [| mr; mk_app cms [| r1; f; pc1; fc; rv; m; ro |] |];
                             mk_app ok [| mr; mk_app cms [| r1n; f; pc1; fc; rv; m; ro |] |]; mk_app ok [| mr; ms1 |]; e; e2 |]
               end)
          | _ =>
              (match e1 with
               | None => mk_app (gref reference:(sf_refl)) [| mk_app ok [| mr; ms1 |] |]
               | Some (e, _) => e
               end)
          end in
        (eqp, ms1, gref reference:(I))
    | ELoad ?n ?a ?kk =>
        (let q' := eval cbv beta iota delta [tset mkR] in $q in if Constr.equal q q' then () else sf_fail "load: Q has mkR/redexes");
        let rdv := match rd with Some rd => rd | None => sf_fail "load to x0" end in
        let rp := match rdpath with Some p => p | None => sf_fail "load to x0" end in
        let (r1, f1, pc1, fc1, rv1) := match Constr.Unsafe.kind kk with
          | Constr.Unsafe.Lambda _ kb =>
              lazy_match! kb with
              | EDone (Core ?r1 ?f1 ?pc1 ?fc1 ?rv1) => (r1, f1, pc1, fc1, rv1)
              | _ => sf_fail "load shape"
              end
          | _ => sf_fail "load shape"
          end in
        (if Constr.equal f1 f then () else sf_fail "F changed");
        (if Constr.equal fc1 fc then () else sf_fail "fcsr changed");
        (if Constr.equal rv1 rv then () else sf_fail "resv changed");
        let fv := match Constr.Unsafe.kind r1 with
          | Constr.Unsafe.App h args => if Int.equal (Array.length args) 5 then sf_get args 3 else sf_fail "load shape"
          | _ => sf_fail "load shape"
          end in
        let nb := eval cbv beta iota delta [width_bytes] in (width_bytes $n) in
        let ext := match Constr.Unsafe.kind '(fun bs : list byte => @bv_extract 64 0 $n (le_bytes_to_word bs)) with
          | Constr.Unsafe.Lambda _ eb => eb
          | _ => sf_fail "ext"
          end in
        let fl := mk_lam @bs '(list byte) (Constr.Unsafe.substnl [ext] 0 fv) in
        let lg := mk_app (gref reference:(sf_load_goal)) [| segs; m; a; nb; fl |] in
        let owd := mk_app (gref reference:(option)) [| wd |] in
        let direct := match draws with [] => tm "directld" (fun () => sf_direct_loadF x z segs m a nb fl n) | _ => None end in
        (if sf_timing then (match direct with Some _ => printf "DIRECT-LD yes" | None => printf "DIRECT-LD no %t draws %i" i (List.length draws) end) else ());
        let (norms, hj) := match direct with
          | Some (vl0, pf) => ([mk_app (gref reference:(Some)) [| wd; vl0 |]], pf)
          | None =>
              let vt := mk_vt x in
              joint (fun () => sf_norm_load2 vt z i) ((owd, lg) :: List.map (fun v => (wd, v)) draws)
          end in
        let (vl, dnorms) := match norms with
          | sv :: dn => (lazy_match! sv with Some ?e => e | _ => sf_fail "load result" end, dn)
          | [] => sf_fail "load result"
          end in
        let pcn := match hk.(h_pc) x i pc sz pc1 with Some (pcn, None) => pcn | _ => sf_fail "load pc" end in
        let core_pair := mk_app (gref reference:(prod)) [| gref reference:(core); ty_mem |] in
        let kt := mk_lam @x wd (mk_app ok [| core_pair;
                     mk_app (gref reference:(pair)) [| gref reference:(core); ty_mem;
                        mk_app (gref reference:(Core)) [| mk_app (gref reference:(bvmap_set)) [| '5%N; wd; rdv; mk_rel 1; rnew |]; f; pc1; fc; rv |]; m |] |]) in
        let r1v := tree_set rp vl rnew in
        let r1n := List.fold_left2 (fun t p vn => tree_set p vn t) r1v dpaths dnorms in
        let ms1 := mk_app cms [| r1n; f; pcn; fc; rv; m; ro |] in
        let (h1, ek) := match draws with
          | [] => (hj, mk_app (gref reference:(sf_refl)) [| mk_app ok [| mr; ms1 |] |])
          | _ =>
              let tys := List.map (fun _ => wd) draws in
              let tyl := tup_ty tys in
              let (_, traw) := tup (List.map (fun v => (wd, v)) draws) in
              let (_, tnorm) := tup (List.map (fun v => (wd, v)) dnorms) in
              let sv := mk_app (gref reference:(Some)) [| wd; vl |] in
              let h1 := pair_eq1 owd tyl lg sv traw tnorm hj in
              let h2 := pair_eq2 owd tyl lg sv traw tnorm hj in
              let projs := tup_proj tys (mk_rel 1) in
              let rh := List.fold_left2 (fun t p pr => tree_set p pr t) r1v dpaths projs in
              let fn := mk_lam @t tyl (mk_app ok [| mr; mk_app cms [| rh; f; pcn; fc; rv; m; ro |] |]) in
              (h1, mk_app (gref reference:(sf_congT)) [| tyl; fn; traw; tnorm; h2 |])
          end in
        let accc := acc_cert a nb in
        let fpp := mk_app (gref reference:(eff_fp_load_intro)) [| accp; n; a; kk; accc;
                     mk_lam @v (mk_app (gref reference:(bv)) [| n |]) (gref reference:(I)) |] in
        (mk_app (gref reference:(sf_install_load)) [| segs; ro; m; a; nb; fl; vl; kt; mk_app ok [| mr; ms1 |]; h1; ek |], ms1, fpp)
    | EStore ?n ?a ?v (EDone (Core ?r1 ?f1 ?pc1 ?fc1 ?rv1)) =>
        (if Constr.equal f1 f then () else sf_fail "F changed");
        (if Constr.equal fc1 fc then () else sf_fail "fcsr changed");
        (if Constr.equal rv1 rv then () else sf_fail "resv changed");
        (if Constr.equal r1 rnew then () else sf_fail "store changed registers");
        let nb := eval cbv beta iota delta [width_bytes] in (width_bytes $n) in
        let bs := mk_app (gref reference:(Z_to_le_bytes)) [| nb; mk_app (gref reference:(bv_unsigned)) [| n; v |] |] in
        let sg := mk_app (gref reference:(sf_store_goal)) [| segs; m; a; nb; bs |] in
        let omem := mk_app (gref reference:(option)) [| ty_mem |] in
        let direct := match draws with [] => tm "directst" (fun () => sf_direct_storeF x segs m a nb n v) | _ => None end in
        (if sf_timing then (match direct with Some _ => printf "DIRECT-ST yes" | None => printf "DIRECT-ST no %t draws %i v %t" i (List.length draws) v end) else ());
        let (norms, hj) := match direct with
          | Some (mn0, pf) => ([mk_app (gref reference:(Some)) [| ty_mem; mn0 |]], pf)
          | None =>
              let vt := mk_vt x in
              joint (fun () => sf_norm_store2 vt i) ((omem, sg) :: List.map (fun v => (wd, v)) draws)
          end in
        let (mn, dn1) := match norms with
          | sm :: dn => (lazy_match! sm with Some ?e => e | _ => sf_fail "store result" end, dn)
          | [] => sf_fail "store result"
          end in
        let (dnorms, hz) := match draws with
          | [] => ([], None)
          | _ => if z then
                   (let (dn2, h2) := joint (fun () => sf_zpasses x) (List.map (fun v => (wd, v)) dn1) in (dn2, Some (dn1, h2)))
                 else (dn1, None)
          end in
        let pcn := match hk.(h_pc) x i pc sz pc1 with Some (pcn, None) => pcn | _ => sf_fail "store pc" end in
        let core_pair := mk_app (gref reference:(prod)) [| gref reference:(core); ty_mem |] in
        let kt := mk_lam @x ty_mem (mk_app ok [| core_pair;
                     mk_app (gref reference:(pair)) [| gref reference:(core); ty_mem; mk_app (gref reference:(Core)) [| rnew; f; pc1; fc; rv |]; mk_rel 1 |] |]) in
        let r1n := List.fold_left2 (fun t p vn => tree_set p vn t) rnew dpaths dnorms in
        let ms1 := mk_app cms [| r1n; f; pcn; fc; rv; mn; ro |] in
        let (h1, ek) := match draws with
          | [] => (hj, mk_app (gref reference:(sf_refl)) [| mk_app ok [| mr; ms1 |] |])
          | _ =>
              let tys := List.map (fun _ => wd) draws in
              let tyl := tup_ty tys in
              let (_, traw) := tup (List.map (fun v => (wd, v)) draws) in
              let (_, tn1) := tup (List.map (fun v => (wd, v)) dn1) in
              let (_, tnorm) := tup (List.map (fun v => (wd, v)) dnorms) in
              let sm := mk_app (gref reference:(Some)) [| ty_mem; mn |] in
              let h1 := pair_eq1 omem tyl sg sm traw tn1 hj in
              let h2 := pair_eq2 omem tyl sg sm traw tn1 hj in
              let h2 := match hz with
                | None => h2
                | Some (_, hz2) => mk_app (gref reference:(sf_trans)) [| tyl; traw; tn1; tnorm; h2; hz2 |]
                end in
              let projs := tup_proj tys (mk_rel 1) in
              let rh := List.fold_left2 (fun t p pr => tree_set p pr t) rnew dpaths projs in
              let fn := mk_lam @t tyl (mk_app ok [| mr; mk_app cms [| rh; f; pcn; fc; rv; mn; ro |] |]) in
              (h1, mk_app (gref reference:(sf_congT)) [| tyl; fn; traw; tnorm; h2 |])
          end in
        let accc := acc_cert a nb in
        let fpp := mk_app (gref reference:(eff_fp_store_intro)) [| accp; n; a; v; mk_app (gref reference:(EDone)) [| mk_app (gref reference:(Core)) [| r1; f1; pc1; fc1; rv1 |] |];
                     accc; gref reference:(I) |] in
        (mk_app (gref reference:(sf_install_store)) [| segs; ro; m; a; nb; bs; mn; kt; mk_app ok [| mr; ms1 |]; h1; ek |], ms1, fpp)
    | _ => sf_fail "raw shape"
    end in
    (if (x.(lit_delta)).(contents) then
       (if has_litself x ms1 then sf_fail "litself delta-instance in Q and a syntactic instance in the new state" else ())
     else ());
    stop 7;
    tm "install" (fun () =>
      let k := tm "k" (fun () => strip_cast open_constr:(_ : evtF $segs $rng $q $ms1)) in
      let term := mk_app (gref reference:(sf_evtF_step)) [| segs; rng; q; r; f; mk_app (gref reference:(Z_to_bv)) [| x.(c_n64); pc |]; fc; rv; m; ro; w; i; sz; ms1; fwp; ecp; dcp; eqp; fpp; k |] in
      (if sf_check then
         match Constr.Unsafe.check term with
         | Val _ => ()
         | Err e => printf "STEPFAST-ILLTYPED %a" (fun () e => Message.of_exn e) e; sf_fail "ill-typed"
         end
       else ());
      match Constr.Unsafe.kind k with
      | Constr.Unsafe.Evar ev _ => tm "exact" (fun () => Std.exact_no_check term; Control.new_goal ev)
      | _ => sf_fail "install: continuation"
      end);
    stop 8;
    tm "clear" (fun () => Std.clear (clear_hyps.(contents)));
    stop 9;
    tm "post" (fun () => lazy_match! goal with
       | [ |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ _) _) ] => ltac1:(iv |- mem_after_store_opt; post_step iv) iv
       | [ |- _ ] => ()
       end);
    (if z then
       lazy_match! goal with
       | [ |- evtF ?segs' ?rng' ?q' (MS ?r' ?f' ?pc' ?fc' ?rv' ?m' ?ro') ] =>
           if Constr.is_var m' then () else
           let (h, mn) := small_goal (fun () => ltac1:(zsimp)) m' '(word -> option byte) in
           let k := strip_cast open_constr:(_ : evtF $segs' $rng' $q' (MS $r' $f' $pc' $fc' $rv' $mn $ro')) in
           let term := mk_app '@sf_evtF_mem [| segs'; rng'; q'; r'; f'; pc'; fc'; rv'; m'; mn; ro'; Control.hyp h; k |] in
           match Constr.Unsafe.kind k with
           | Constr.Unsafe.Evar ev _ => Std.exact_no_check term; Control.new_goal ev; Std.clear [h]
           | _ => sf_fail "install: continuation"
           end
       end
     else ())
  | [ |- _ ] => sf_fail "goal shape"
  end.

Ltac2 sfH_step (hk : sf_hooks) (z : bool) : unit :=
  let ph := { contents := 0 } in
  if Bool.neg sf_debug then sfH_step_ hk ph z else
  Control.plus (fun () => sfH_step_ hk ph z)
    (fun e => (if sf_debug then
                 (lazy_match! goal with
                  | [ |- evtF _ _ _ (MS _ _ ?pc _ _ _ _) ] => printf "STEPFASTF-PHASE %i at pc %t" (ph.(contents)) pc
                  | [ |- _ ] => printf "STEPFASTF-PHASE %i" (ph.(contents))
                  end) else ()); Control.zero e).

(** The library's sfF_core in its default mode (sfF_mode 1): the fast step, else the Ltac1 step. *)
Ltac2 sfH_core1 (hk : sf_hooks) (z : bool) : unit :=
  Control.once (fun () =>
    Control.plus (fun () => sfH_step hk z)
      (fun e => (if sf_debug then printf "STEPFASTF-FALLBACK %a" (fun () e => Message.of_exn e) e else ()); sfF_old z)).

Ltac2 sfH_core (hk : sf_hooks) (z : bool) : unit := Control.enter (fun () => sfH_core1 hk z).
End StepH.
Import StepH.
Import ListNotations.
Open Scope Z_scope.

(** The next pc of a step at [a + k], put back in the form [a + k']. *)
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma evtF_pc_add : forall segs RNG (Q : machine_state -> Prop) R F a k c k' fc rv m ro,
  k' = k + c ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 (a + k')) fc rv m ro) ->
  evtF segs RNG Q (MS R F (bv_add (Z_to_bv 64 (a + k)) (Z_to_bv 64 c)) fc rv m ro).
Proof. intros segs RNG Q R F a k c k' fc rv m ro -> K. rewrite add_lits. rewrite <- Z.add_assoc. exact K. Qed.

Ltac pc_add :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (bv_add (Z_to_bv 64 (?a + ?k)) (Z_to_bv 64 ?c)) _ _ _ _) =>
      let k' := eval vm_compute in (k + c) in
      apply (evtF_pc_add _ _ _ _ _ a k c k'); [reflexivity|]
  end.

Import Ltac2.Ltac2 Ltac2.Printf.
Import Ltac2.Bool.
Import Ltac2.Bool.BoolNotations.
Set Default Proof Mode "Classic".

(** The fetch hook: the hypothesis for the goal's segs and pc. *)
Ltac2 hyp_fetch (segs : constr) (pc : constr) : constr * (sf_ctx -> constr) :=
  let found := List.find_opt (fun (_, b, t) =>
      match b with
      | Some _ => false
      | None => lazy_match! t with
                | fetch_word ?segs' (Z_to_bv 64 ?pc') = Some _ => Bool.and (Constr.equal segs' segs) (Constr.equal pc' pc)
                | _ => false
                end
      end) (Control.hyps ()) in
  match found with
  | Some (h, _, t) => (lazy_match! t with _ = Some ?w => w end, fun _ => Control.hyp h)
  | None => sf_fail "no fetch hypothesis for this pc"
  end.

(** The next-pc hook at a symbolic pc [p]. *)
Ltac2 sym_add (a : constr) (b : constr) : constr :=
  Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(Z.add)) [| a; b |]).
Ltac2 sym_direct_pc (x : sf_ctx) (i : constr) (pc : constr) (sz : constr) (pc1 : constr) : (constr * constr option) option :=
  let ztobv := gref reference:(Z_to_bv) in
  let n64 := x.(c_n64) in
  let zrefl t := mk_app (gref reference:(eq_refl)) [| gref reference:(Z); t |] in
  lazy_match! i with
  | Jalr ?rd0 _ _ =>
      (match reg_int rd0 with Some n => if Int.equal n 0 then None else sf_fail "jalr" | None => sf_fail "jalr" end)
  | Jal _ ?imm =>
      let t := sym_add pc (signed_lit imm) in
      lazy_match! pc1 with
      | @bv_add 64 (Z_to_bv 64 ?p) (@sext ?n 64 ?imm') =>
          Some (mk_app ztobv [| n64; t |], Some (mk_app (gref reference:(sf_btgt)) [| p; t; n; imm'; zrefl t |]))
      | _ => None
      end
  | Branch _ _ _ ?imm =>
      match Constr.Unsafe.kind pc1 with
      | Constr.Unsafe.Case ci ret iv c brs =>
          if Int.equal (Array.length brs) 2 then
            lazy_match! (sf_get brs 0) with
            | @bv_add 64 (Z_to_bv 64 ?p) (@sext ?n 64 ?imm') =>
                lazy_match! (sf_get brs 1) with
                | @bv_add 64 (Z_to_bv 64 _) (Z_to_bv 64 ?sz') =>
                    let t := sym_add pc (signed_lit imm) in
                    let f := sym_add pc sz in
                    let c' := subst_w0 (gref reference:(w0)) (mk_app ztobv [| n64; gref reference:(Z0) |]) c in
                    if bad x c' then None else
                    Some (Constr.Unsafe.make (Constr.Unsafe.Case ci ret iv c' [| mk_app ztobv [| n64; t |]; mk_app ztobv [| n64; f |] |]),
                          Some (mk_app (gref reference:(sf_branch_pc)) [| c'; p; t; f; sz'; n; imm'; zrefl t; zrefl f |]))
                | _ => None
                end
            | _ => None
            end
          else None
      | _ => None
      end
  | _ => Some (pc1, None)
  end.

Ltac2 sym_hooks () : sf_hooks := { h_fetch := hyp_fetch; h_pc := sym_direct_pc }.

Ltac2 sym_step (z : bool) : unit := Control.once (fun () => sfH_step (sym_hooks ()) z).

(** One fast step of an instruction that is not a jump or branch, with the fetch hypothesis for the goal's pc;
    then the pc in the form [a + k']. *)
Ltac sfast := ltac2:(sym_step false); try pc_add.
Ltac zsfast := ltac2:(sym_step true); try pc_add.

(** One symbolic step as SymStep.sstep3, with this fast stepper for instructions other than jal to a symbol, jalr
    and lr/sc; the Ltac1 path where it fails (printing FALLBACK). *)
Ltac sstep4 CA OK :=
  let HF := fresh "HF" in
  sfetch CA OK HF;
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (jal_word _ _)) => sstep_j CA OK HF
  | _ = Some (Z_to_bv 32 (auipc_word _ _)) => sstep_pair CA OK HF
  | _ = Some (Z_to_bv 32 ?wz) =>
      let d := eval vm_compute in (decode_any (Z_to_bv 32 wz)) in
      lazymatch d with
      | Some (Lr _ _ _ _ _, _) => sstep_amo HF
      | Some (Sc _ _ _ _ _ _, _) => sstep_amo HF
      | Some (Jal _ _, _) => sstep_w HF
      | Some (Jalr _ _ _, _) => first [ sfast; clear HF | sstep_w HF ]
      | _ => first [ sfast; clear HF | idtac "FALLBACK" wz; sstep_w HF ]
      end
  end;
  zsimp; pcnorm.
End SymFast.

Module SymLo.
(* module SymLo (shared walk): steps for the auipc pairs whose low part is not the [addi] right after
   the auipc (SymStep.sstep_pair covers that one): a lone [auipc] step, and the low part as a load or a jalr,
   anywhere after its auipc.  The decode of each low part is OffsetLo.v's, for any filled immediate.
   - sym_auipc: [auipc rd] filled from [t] at [pc] sets rd to [pc + hi20 (t - pc) * 2^12];
   - sstep_lo_load: a load whose base register holds that value and whose immediate is [lo12 (t - pc)] reads at
     [t]; the read itself is the library's (solve_load);
   - sym_jalr_lo: a jalr likewise jumps to [t] ([t] even);
   - sym_addi_lo: an addi likewise sets its rd to [t] (any distance, any registers). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepF.
Import OffsetPair OffsetLo CodeAt SymStep.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma load_lo_not_ecall : forall f3 rd rs d, 0 <= f3 < 7 -> 0 <= rd < 32 -> 0 <= rs < 32 ->
  is_ecall (Z_to_bv 32 (ilo_word (load_word f3 rd rs) d)) = false.
Proof. intros f3 rd rs d Hf Hrd Hrs. apply ilo_not_ecall; lfld. Qed.

Lemma jalr_lo_not_ecall : forall rd rs d, 0 <= rd < 32 -> 0 <= rs < 32 ->
  is_ecall (Z_to_bv 32 (ilo_word (jalr_word rd rs) d)) = false.
Proof. intros rd rs d Hrd Hrs. apply ilo_not_ecall; lfld. Qed.

(** The base register's value [x] (an auipc at [p] set it), plus the low part, is [t]. *)
Lemma lo_value_x : forall x p t, x = p + hi20 (t - p) * 2^12 ->
  (Z_to_bv 64 x + sext 64 (Z_to_bv 12 (lo12 (t - p))))%bv = Z_to_bv 64 t.
Proof.
  intros x p t ->. rewrite addi_lo_value by apply lo12_range. f_equal. apply pair_target.
Qed.

(** A lone [auipc rd] filled from the symbol address [t]. *)
Lemma sym_auipc : forall segs RNG (Q : machine_state -> Prop) R F pc fc rv m ro rd t,
  fetch_word segs (Z_to_bv 64 pc) = Some (Z_to_bv 32 (auipc_word rd (t - pc))) ->
  1 <= rd < 32 -> pair_fits (t - pc) = true ->
  evtF segs RNG Q (MS (bvmap_set (Z_to_bv 5 rd) (Z_to_bv 64 (pc + hi20 (t - pc) * 2^12)) R) F (Z_to_bv 64 (pc + 4))
                     fc rv m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc fc rv m ro rd t HF Hrd Hfit K.
  pose proof (hi20_range _ Hfit) as HR.
  eapply (evtF_step_acc segs RNG Q _ _ []); [reflexivity | | constructor | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro _ (Auipc (Z_to_bv 5 rd) (Z_to_bv 20 (hi20 (t - pc)))) 4 HF
             (auipc_not_ecall rd (t - pc) ltac:(lia)) (auipc_decode rd (t - pc) ltac:(lia))).
  cbv beta iota zeta delta [exec rset with_pc with_regs c_regs c_fregs c_pc c_fcsr c_resv lift_resultF
                       interp_eff_accesses MS_of_core].
  rewrite (is_x0_lit rd Hrd), auipc_target by exact HR. rewrite add_lits. reflexivity.
Qed.

(** A jalr low part: the base register [rs] holds [x], set by the auipc at [p]; the jump goes to [t]. *)
Lemma sym_jalr_lo : forall segs RNG (Q : machine_state -> Prop) R F pc fc rv m ro rd rs p t x,
  fetch_word segs (Z_to_bv 64 pc) = Some (Z_to_bv 32 (ilo_word (jalr_word rd rs) (t - p))) ->
  0 <= rd < 32 -> 1 <= rs < 32 ->
  reg_get R (Z_to_bv 5 rs) = Z_to_bv 64 x -> x = p + hi20 (t - p) * 2^12 ->
  0 <= t < 2^64 -> t mod 2 = 0 ->
  evtF segs RNG Q (MS (if is_x0 (Z_to_bv 5 rd) then R else bvmap_set (Z_to_bv 5 rd) (Z_to_bv 64 (pc + 4)) R)
                     F (Z_to_bv 64 t) fc rv m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc fc rv m ro rd rs p t x HF Hrd Hrs HX Ex Ht He K.
  eapply (evtF_step_acc segs RNG Q _ _ []); [reflexivity | | constructor | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro _ (Jalr (Z_to_bv 5 rd) (Z_to_bv 5 rs) (Z_to_bv 12 (lo12 (t - p))))
             4 HF (jalr_lo_not_ecall rd rs (t - p) Hrd ltac:(lia)) (jalr_lo_decode rd rs (t - p) Hrd ltac:(lia))).
  cbv beta iota zeta delta [exec rget rset with_pc with_regs c_regs c_fregs c_pc c_fcsr c_resv lift_resultF
                       interp_eff_accesses MS_of_core].
  rewrite (is_x0_lit rs Hrs). cbv iota. rewrite HX, (lo_value_x x p t Ex).
  try change w1 with (Z_to_bv 64 1). rewrite ret_pc_fold, ret_pc_even by lia. rewrite add_lits.
  destruct (is_x0 (Z_to_bv 5 rd)); reflexivity.
Qed.

(** An addi low part: the base register [rs] holds [x], set by the auipc at [p]; rd gets [t]. *)
Lemma sym_addi_lo : forall segs RNG (Q : machine_state -> Prop) R F pc fc rv m ro rd rs p t x,
  fetch_word segs (Z_to_bv 64 pc) = Some (Z_to_bv 32 (ilo_word (addi_word rd rs) (t - p))) ->
  1 <= rd < 32 -> 1 <= rs < 32 ->
  reg_get R (Z_to_bv 5 rs) = Z_to_bv 64 x -> x = p + hi20 (t - p) * 2^12 ->
  evtF segs RNG Q (MS (bvmap_set (Z_to_bv 5 rd) (Z_to_bv 64 t) R) F (Z_to_bv 64 (pc + 4)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc fc rv m ro rd rs p t x HF Hrd Hrs HX Ex K.
  eapply (evtF_step_acc segs RNG Q _ _ []); [reflexivity | | constructor | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro _
             (OpImm ALU_ADD (Z_to_bv 5 rd) (Z_to_bv 5 rs) (Z_to_bv 12 (lo12 (t - p)))) 4 HF
             (addi_lo_not_ecall rd rs (t - p) ltac:(lia) ltac:(lia)) (addi_lo_decode rd rs (t - p) ltac:(lia) ltac:(lia))).
  cbv beta iota zeta delta [exec rset rget with_pc with_regs c_regs c_fregs c_pc c_fcsr c_resv lift_resultF
                       interp_eff_accesses MS_of_core alu64 alu].
  rewrite (is_x0_lit rd Hrd), (is_x0_lit rs Hrs). cbv iota.
  rewrite HX, (lo_value_x x p t Ex), add_lits. reflexivity.
Qed.

(** A fence is a no-op.  One lemma, because the library's step pipeline runs its whole generic
    rewrite list for it (vnorm_rw_for's default case, run twice). *)
Lemma sym_fence : forall segs RNG (Q : machine_state -> Prop) R F pc fc rv m ro w f1 f2 f3 rd rs,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Fence f1 f2 f3 rd rs, 4) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 (pc + 4)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc fc rv m ro w f1 f2 f3 rd rs HF HE HD K.
  eapply (evtF_step_acc segs RNG Q _ _ []); [reflexivity | | constructor | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro w (Fence f1 f2 f3 rd rs) 4 HF HE HD).
  cbv beta iota zeta delta [exec with_pc c_regs c_fregs c_pc c_fcsr c_resv lift_resultF interp_eff_accesses MS_of_core].
  rewrite add_lits. reflexivity.
Qed.

Ltac sstep_fence HF :=
  lazymatch type of HF with fetch_word ?segs (Z_to_bv 64 ?pc) = Some ?w =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (Fence ?f1 ?f2 ?f3 ?rd ?rs, _) =>
      eapply (sym_fence segs _ _ _ _ pc _ _ _ _ w f1 f2 f3 rd rs HF ltac:(vm_compute; reflexivity)
                ltac:(vm_compute; reflexivity));
      clear HF
    end
  end.

(** The address of a low part, [base + lo12 (t - p)] with base the auipc's value, as [t]. *)
Ltac lo_fold :=
  lazymatch goal with
  | |- context [(Z_to_bv 64 ?x + sext 64 (Z_to_bv 12 (lo12 (?t - ?p))))%bv] =>
      rewrite (lo_value_x x p t ltac:(reflexivity))
  end.

(** The fetch [HF] of a low part at [a + k] for the auipc at [a + k - back], with [k - back] computed. *)
Ltac lo_norm HF :=
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (ilo_word _ (_ - (?a + ?k - ?back)))) =>
      let k0 := eval vm_compute in (k - back) in
      replace (a + k - back) with (a + k0) in HF by lia
  end.

(** Step an [auipc] item alone. *)
Ltac sstep_auipc CA OK HF :=
  lazymatch type of HF with
  | fetch_word ?segs (Z_to_bv 64 (?a + ?k)) = Some (Z_to_bv 32 (auipc_word ?rd (?t - (?a + ?k)))) =>
    let J := fresh "J" in
    let l := code_term OK in
    let i := eval vm_compute in (Z.to_nat (k / 4)) in
    let it := code_item l i in
    pose proof (item_ok_at a l k OK (@eq_refl bool true) : item_okb a k it = true) as J;
    cbn [item_okb] in J;
    apply andb_true_iff in J as [_ J];
    eapply (sym_auipc segs _ _ _ _ (a + k) _ _ _ _ rd t HF ltac:(lia) J);
    clear HF J; simp_is_x0; simp_regs
  end.

(** Step a load low part: the library's step pipeline, with the address folded to [t] before the read. *)
Ltac sstep_lo_load HF :=
  try lo_norm HF;  (* already done when SymLd.sstep_lo_load2 falls back here (an lb) *)
  lazymatch type of HF with
  | fetch_word ?segs (Z_to_bv 64 ?pc') = Some (Z_to_bv 32 (ilo_word (load_word ?f3 ?rd ?rs) ?d)) =>
    let sz := eval vm_compute in (ld_sz f3) in
    let sg := eval vm_compute in (ld_sg f3) in
    let i := constr:(Load sz sg (Z_to_bv 5 rd) (Z_to_bv 5 rs) (Z_to_bv 12 (lo12 d))) in
    lazymatch goal with |- evtF ?segs ?RNG ?Q (MS ?R ?F ?pc ?fc ?rv ?m ?ro) =>
      eapply (evtF_step_acc segs RNG);
      [ reflexivity
      | rewrite (stepF_gen segs R F pc fc rv m ro _ i 4 HF
                   (load_lo_not_ecall f3 rd rs d ltac:(lia) ltac:(lia) ltac:(lia))
                   (load_lo_decode f3 rd rs d ltac:(lia) ltac:(lia) ltac:(lia)));
        exec_cbv; simp_is_x0; simp_regs; lo_fold; vnorm_for i;
        try solve_load; reflexivity
      | solve_accs
      | simp_regs; vnorm_for i; mem_after_store_opt; post_step i ];
      clear HF
    end
  end.

(** Step a jalr low part (a call or tail call through an auipc pair). *)
Ltac sstep_lo_jalr HF :=
  lo_norm HF;
  lazymatch type of HF with
  | fetch_word ?segs (Z_to_bv 64 ?pc) = Some (Z_to_bv 32 (ilo_word (jalr_word ?rd ?rs) (?t - ?p))) =>
    eapply (sym_jalr_lo segs _ _ _ _ pc _ _ _ _ rd rs p t _ HF ltac:(lia) ltac:(lia));
    [ simp_regs; reflexivity | reflexivity | lia | first [assumption | lia] | ];
    clear HF; simp_is_x0; simp_regs
  end.

(** Step an addi low part. *)
Ltac sstep_lo_addi HF :=
  lo_norm HF;
  lazymatch type of HF with
  | fetch_word ?segs (Z_to_bv 64 ?pc) = Some (Z_to_bv 32 (ilo_word (addi_word ?rd ?rs) (?t - ?p))) =>
    eapply (sym_addi_lo segs _ _ _ _ pc _ _ _ _ rd rs p t _ HF ltac:(lia) ltac:(lia));
    [ simp_regs; reflexivity | reflexivity | ];
    clear HF; simp_is_x0; simp_regs
  end.

(** One symbolic step of any item: SymStep.sstep3, plus a lone auipc, load / jalr / addi low parts and fences. *)
Ltac sstep5 CA OK :=
  let HF := fresh "HF" in
  sfetch CA OK HF;
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (jal_word _ _)) => sstep_j CA OK HF
  | _ = Some (Z_to_bv 32 (auipc_word _ _)) => first [ sstep_pair CA OK HF | sstep_auipc CA OK HF ]
  | _ = Some (Z_to_bv 32 (ilo_word (load_word _ _ _) _)) => sstep_lo_load HF
  | _ = Some (Z_to_bv 32 (ilo_word (jalr_word _ _) _)) => sstep_lo_jalr HF
  | _ = Some (Z_to_bv 32 (ilo_word (addi_word _ _) _)) => sstep_lo_addi HF
  | _ = Some (Z_to_bv 32 ?wz) =>
      let d := eval vm_compute in (decode_any (Z_to_bv 32 wz)) in
      lazymatch d with
      | Some (Lr _ _ _ _ _, _) => sstep_amo HF
      | Some (Sc _ _ _ _ _ _, _) => sstep_amo HF
      | Some (Fence _ _ _ _ _, _) => sstep_fence HF
      | _ => sstep_w HF
      end
  end;
  zsimp; pcnorm.
End SymLo.

Module SymLd.
(* module SymLd (shared walk): one lemma each for the two common low-part loads of an auipc pair, [ld]
   and [lbu] (223 and 45 of the 277 low-part loads in the 93 shared functions), as SymAmo.v
   for lr/sc.  SymLo.sstep_lo_load runs the library's step pipeline for them.
   - sym_ld_lo: [ld rd, lo(t)(rs)], rs set by the auipc at [p], reads the 8 bytes [le8 v] at [t]: rd gets v;
   - sym_lbu_lo: [lbu rd, lo(t)(rs)] reads the byte [b] at [t]: rd gets [zxb b].
   The read is a hypothesis; the tactic takes it from a cell of an rw_cells or ro_cells fact at [t]. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepF.
Import OffsetPair OffsetLo CodeAt SymStep SymLo SymAmo.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma rng_accn : forall RNG s (n : nat), rng RNG s (Z.of_nat n) -> (1 <= n)%nat -> Forall (acc_in RNG) [(Z_to_bv 64 s, n)].
Proof.
  intros RNG s n H Hn. constructor; [|constructor].
  eapply (rng_acc_lit RNG s (Z.of_nat n) s n H); lia.
Qed.

Lemma sym_ld_lo : forall segs RNG (Q : machine_state -> Prop) R F pc fc rv m ro rd rs p t x v,
  fetch_word segs (Z_to_bv 64 pc) = Some (Z_to_bv 32 (ilo_word (load_word 3 rd rs) (t - p))) ->
  1 <= rd < 32 -> 1 <= rs < 32 ->
  reg_get R (Z_to_bv 5 rs) = Z_to_bv 64 x -> x = p + hi20 (t - p) * 2^12 ->
  ov_read_bytes segs m (Z_to_bv 64 t) 8 = Some (le8 v) -> rng RNG t 8 ->
  evtF segs RNG Q (MS (bvmap_set (Z_to_bv 5 rd) v R) F (Z_to_bv 64 (pc + 4)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc fc rv m ro rd rs p t x v HF Hrd Hrs HX Ex HRD HG K.
  eapply (evtF_step_acc segs RNG Q _ _ [(Z_to_bv 64 t, 8%nat)]); [reflexivity | | apply rng_accn; [exact HG | lia] | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro _ (Load (ld_sz 3) (ld_sg 3) (Z_to_bv 5 rd) (Z_to_bv 5 rs)
             (Z_to_bv 12 (lo12 (t - p)))) 4 HF
             (load_lo_not_ecall 3 rd rs (t - p) ltac:(lia) ltac:(lia) ltac:(lia))
             (load_lo_decode 3 rd rs (t - p) ltac:(lia) ltac:(lia) ltac:(lia))).
  cbv beta iota zeta delta [exec load_val ld_sz rget rset with_pc with_regs c_regs c_fregs c_pc c_fcsr c_resv
                       lift_resultF interp_eff_accesses width_bytes].
  rewrite (is_x0_lit rs Hrs), HX, (lo_value_x x p t Ex). cbv beta iota.
  rewrite HRD. cbv beta iota. rewrite load_u64, (is_x0_lit rd Hrd).
  cbv beta iota delta [MS_of_core c_regs c_fregs c_pc c_fcsr c_resv]. rewrite add_lits. reflexivity.
Qed.

Lemma sym_lbu_lo : forall segs RNG (Q : machine_state -> Prop) R F pc fc rv m ro rd rs p t x b,
  fetch_word segs (Z_to_bv 64 pc) = Some (Z_to_bv 32 (ilo_word (load_word 4 rd rs) (t - p))) ->
  1 <= rd < 32 -> 1 <= rs < 32 ->
  reg_get R (Z_to_bv 5 rs) = Z_to_bv 64 x -> x = p + hi20 (t - p) * 2^12 ->
  ov_read_bytes segs m (Z_to_bv 64 t) 1 = Some [b] -> rng RNG t 1 ->
  evtF segs RNG Q (MS (bvmap_set (Z_to_bv 5 rd) (zxb b) R) F (Z_to_bv 64 (pc + 4)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc fc rv m ro rd rs p t x b HF Hrd Hrs HX Ex HRD HG K.
  eapply (evtF_step_acc segs RNG Q _ _ [(Z_to_bv 64 t, 1%nat)]); [reflexivity | | apply rng_accn; [exact HG | lia] | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro _ (Load (ld_sz 4) (ld_sg 4) (Z_to_bv 5 rd) (Z_to_bv 5 rs)
             (Z_to_bv 12 (lo12 (t - p)))) 4 HF
             (load_lo_not_ecall 4 rd rs (t - p) ltac:(lia) ltac:(lia) ltac:(lia))
             (load_lo_decode 4 rd rs (t - p) ltac:(lia) ltac:(lia) ltac:(lia))).
  cbv beta iota zeta delta [exec load_val ld_sz ld_sg rget rset with_pc with_regs c_regs c_fregs c_pc c_fcsr c_resv
                       lift_resultF interp_eff_accesses width_bytes].
  rewrite (is_x0_lit rs Hrs), HX, (lo_value_x x p t Ex). cbv beta iota.
  rewrite HRD. cbv beta iota. rewrite zext_extract_byte, (is_x0_lit rd Hrd).
  cbv beta iota delta [MS_of_core c_regs c_fregs c_pc c_fcsr c_resv]. rewrite add_lits. reflexivity.
Qed.

(** The read of [n] bytes at [s] from a cell of an rw_cells or ro_cells fact at [s] or at [A + c] (c a literal):
    [k_ret c0 RD] with [RD : ov_read_bytes segs m (Z_to_bv 64 s) n = Some (cbytes c0)]. *)
Ltac ld_cell segs m s n k_ret :=
  let at0 A cs k EQ isrw H :=
    let c := eval_cell_at cs k in
    lazymatch c with Some ?c0 =>
      lazymatch isrw with
      | true => k_ret c0 constr:(rw_cells_read_at segs m A cs k c0 n (Z_to_bv 64 s) H eq_refl eq_refl EQ)
      | false => k_ret c0 constr:(ro_cells_read_at segs m A cs k c0 n (Z_to_bv 64 s) H eq_refl eq_refl EQ)
      end
    end in
  first [ lazymatch goal with H : rw_cells segs m s ?cs |- _ =>
            at0 s cs O constr:(f_equal (Z_to_bv 64) (eq_sym (Z.add_0_r s))) true H end
        | lazymatch goal with H : ro_cells segs m s ?cs |- _ =>
            at0 s cs O constr:(f_equal (Z_to_bv 64) (eq_sym (Z.add_0_r s))) false H end
        | lazymatch s with
          | (?A + ?c)%Z => is_Zlit c;
              let kn := eval vm_compute in (Z.to_nat c) in
              first [ lazymatch goal with H : rw_cells segs m A ?cs |- _ =>
                        at0 A cs kn constr:(@eq_refl word (Z_to_bv 64 s)) true H end
                    | lazymatch goal with H : ro_cells segs m A ?cs |- _ =>
                        at0 A cs kn constr:(@eq_refl word (Z_to_bv 64 s)) false H end ]
          end ].

(** SymLo.lo_norm without lia: the auipc's offset [k - back] computed, by one rewrite. *)
Lemma lo_norm_eq : forall a k back k0, k - back = k0 -> a + k - back = a + k0.
Proof. intros a k back k0 <-. lia. Qed.
Ltac lo_norm2 HF :=
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (ilo_word _ (_ - (?a + ?k - ?back)))) =>
      let k0 := eval vm_compute in (k - back) in
      rewrite (lo_norm_eq a k back k0 eq_refl) in HF
  end.

Ltac reg_range := split; [ apply Z.leb_le | apply Z.ltb_lt ]; reflexivity.

Ltac ld_rng := first [ assumption | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | lia] end ].

(** A load low part: ld or lbu by the lemmas above, else SymLo.sstep_lo_load. *)
Ltac sstep_lo_load2 HF :=
  lo_norm2 HF;
  first [
    lazymatch type of HF with
    | fetch_word ?segs (Z_to_bv 64 ?pc) = Some (Z_to_bv 32 (ilo_word (load_word ?f3 ?rd ?rs) (?t - ?p))) =>
      lazymatch goal with |- evtF segs ?RNG ?Q (MS ?R ?F _ ?fc ?rv ?m ?ro) =>
        let x := reg_of R (Z_to_bv 5 rs) in
        lazymatch x with Z_to_bv 64 ?xz =>
        lazymatch f3 with
        | 3 => ld_cell segs m t 8%nat ltac:(fun c0 RD =>
                 lazymatch c0 with C8 ?v =>
                   refine (sym_ld_lo segs RNG Q R F pc fc rv m ro rd rs p t xz v HF
                             ltac:(reg_range) ltac:(reg_range) eq_refl eq_refl RD ltac:(ld_rng) _)
                 end)
        | 4 => ld_cell segs m t 1%nat ltac:(fun c0 RD =>
                 lazymatch c0 with C1 ?b =>
                   refine (sym_lbu_lo segs RNG Q R F pc fc rv m ro rd rs p t xz b HF
                             ltac:(reg_range) ltac:(reg_range) eq_refl eq_refl RD ltac:(ld_rng) _)
                 end)
        end end
      end
    end; clear HF; simp_regs
  | sstep_lo_load HF ].
End SymLd.

Module SymStep2.
(* module SymStep2 (shared walk): the one symbolic step for shared walks, [sstep8 CA OK]:
   - the fetch [sfetchq]: the item read out of the folded code list by SymStep.code_item (lazy, not vm_compute) and
     checked by conversion (SymStep.sfetch runs cbn over the whole list);
   - a word with no field: the fast stepper with its own simplification (zsfast, as the zstep of a walk of one
     build); zsimp on the whole goal only after the Ltac1 steps; this includes a jal with no symbol field (a j inside
     the function: SymFast's pc hook gives its target, in place of the slower Ltac1 path);
   - lr.w / sc.w: SymAmo.v's lemmas (sstep_lr, sstep_sc) instead of the slower Ltac1 pipeline;
   - a low-part ld or lbu: module SymLd's lemmas (sstep_lo_load2) instead of the slower Ltac1 pipeline;
   - a low-part addi (auipc and addi to different registers): SymLo.sym_addi_lo without lia (sstep_lo_addi2);
   - fence: SymLo.sym_fence; the auipc and the other low-part steps: SymStep.v and module SymLo.
   A walk with stores also wants, for the store bookkeeping's disjointness goals, lia on its own separation facts
   first; those lines name the walk's hypotheses, so they are in the walk. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepF.
Import OffsetPair OffsetLo CodeAt SymStep SymLo SymFast SymAmo SymLd.
Import ListNotations.
Open Scope Z_scope.

Ltac nth_item i l :=
  lazymatch i with
  | O => lazymatch l with cons ?x _ => x end
  | S ?j => lazymatch l with cons _ ?r => nth_item j r end
  end.

(** The fetch at the goal's pc [a + k], from the code hypothesis [CA : code_at segs a (fill a l)] (with [l] a
    literal list or a constant applied to its parameters) and [OK : items_okb a 0 l = true].  The list stays
    folded in the proof term and the item comes from SymStep.code_item (lazy, not vm_compute). *)
Ltac sfetchq CA OK HF :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ (Z_to_bv 64 (?a + ?k)) _ _ _ _) =>
    lazymatch type of CA with code_at segs a (fill a _) =>
      let l := code_term OK in
      let i := eval vm_compute in (Z.to_nat (k / 4)) in
      let it := code_item l i in
      let wz := eval cbv beta iota delta [item_word] in (item_word a k it) in
      pose proof (fetch_item segs a l k CA OK (@eq_refl bool true)
                  : fetch_word segs (Z_to_bv 64 (a + k)) = Some (Z_to_bv 32 wz)) as HF
    end
  end.

(** An addi low part (auipc and addi with different registers, so not one pair step) without lia: SymLo.sym_addi_lo
    with the offset by SymLd.lo_norm2 and the register bounds by computation.  SymLo.sstep_lo_addi runs lia three
    times in the walk's full context. *)
Ltac sstep_lo_addi2 HF :=
  lo_norm2 HF;
  first [
    lazymatch type of HF with
    | fetch_word ?segs (Z_to_bv 64 ?pc) = Some (Z_to_bv 32 (ilo_word (addi_word ?rd ?rs) (?t - ?p))) =>
      lazymatch goal with |- evtF segs ?RNG ?Q (MS ?R ?F _ ?fc ?rv ?m ?ro) =>
        let x := reg_of R (Z_to_bv 5 rs) in
        lazymatch x with Z_to_bv 64 ?xz =>
          refine (sym_addi_lo segs RNG Q R F pc fc rv m ro rd rs p t xz HF
                    ltac:(reg_range) ltac:(reg_range) eq_refl eq_refl _)
        end
      end
    end; clear HF; simp_regs
  | sstep_lo_addi HF ].

Ltac sstep8 CA OK :=
  let HF := fresh "HF" in
  sfetchq CA OK HF;
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (jal_word _ _)) => sstep_j CA OK HF; zsimp
  | _ = Some (Z_to_bv 32 (auipc_word _ _)) => first [ sstep_pair CA OK HF | sstep_auipc CA OK HF ]; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (load_word _ _ _) _)) => sstep_lo_load2 HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (jalr_word _ _) _)) => sstep_lo_jalr HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (addi_word _ _) _)) => sstep_lo_addi2 HF; zsimp
  | _ = Some (Z_to_bv 32 ?wz) =>
      let d := eval vm_compute in (decode_any (Z_to_bv 32 wz)) in
      lazymatch d with
      | Some (Lr _ _ _ _ _, _) => first [ sstep_lr HF | sstep_amo HF ]; zsimp
      | Some (Sc _ _ _ _ _ _, _) => first [ sstep_sc HF | sstep_amo HF ]; zsimp
      | Some (Jal _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Jalr _ _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Fence _ _ _ _ _, _) => sstep_fence HF
      | _ => first [ zsfast; clear HF | idtac "FALLBACK" wz; sstep_w HF; zsimp ]
      end
  end;
  pcnorm.
End SymStep2.
